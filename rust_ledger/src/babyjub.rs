//! Exact circomlib-compatible BN254 BabyJubJub twisted Edwards curve (`a = 168700`, `d = 168696`)
//! matching `circuits/src/combo_b_constants.json` generators G and H.

use ark_bn254::Fr;
use ark_ff::{Field, One, PrimeField, Zero};
use std::str::FromStr;

pub const BJ_A_U64: u64 = 168700;
pub const BJ_D_U64: u64 = 168696;

pub const BJ_BASE8_X_DEC: &str =
    "5299619240641551281634865583518297030282874472190772894086521144482721001553";
pub const BJ_BASE8_Y_DEC: &str =
    "16950150798460657717958625567821834550301663161624707787222815936182638968203";

pub const BJ_PEDERSEN_H_X_DEC: &str =
    "19315996091647167247237929709850676182921959191448654900703916858328317570395";
pub const BJ_PEDERSEN_H_Y_DEC: &str =
    "13706822281691260820320308261771569155142799349315850066800068520848335054646";

pub fn fr_to_dec(x: &Fr) -> String {
    x.into_bigint().to_string()
}

pub fn parse_fr_dec_strict(s: &str) -> Result<Fr, String> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("non-decimal Fr string: {}", s));
    }
    if s.len() > 1 && s.starts_with('0') {
        return Err(format!("non-canonical leading zero Fr string: {}", s));
    }
    let bi = num_bigint::BigUint::parse_bytes(s.as_bytes(), 10)
        .ok_or_else(|| format!("BigUint parse failed for Fr: {}", s))?;
    let modulus = num_bigint::BigUint::from_bytes_le(&ark_ff::BigInteger::to_bytes_le(&Fr::MODULUS));
    if bi >= modulus {
        return Err(format!("Fr value >= scalar field modulus: {}", s));
    }
    Fr::from_str(s).map_err(|_| format!("ark Fr parse failed: {}", s))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BjAffine {
    pub x: Fr,
    pub y: Fr,
}

#[derive(Clone, Copy, Debug)]
pub struct BjExtended {
    pub x: Fr,
    pub y: Fr,
    pub t: Fr,
    pub z: Fr,
}

impl BjAffine {
    #[inline]
    pub fn identity() -> Self {
        Self { x: Fr::zero(), y: Fr::one() }
    }

    pub fn base8() -> Self {
        Self {
            x: Fr::from_str(BJ_BASE8_X_DEC).unwrap(),
            y: Fr::from_str(BJ_BASE8_Y_DEC).unwrap(),
        }
    }

    pub fn pedersen_h() -> Self {
        Self {
            x: Fr::from_str(BJ_PEDERSEN_H_X_DEC).unwrap(),
            y: Fr::from_str(BJ_PEDERSEN_H_Y_DEC).unwrap(),
        }
    }

    pub fn from_dec_strings(x_dec: &str, y_dec: &str) -> Result<Self, String> {
        let x = parse_fr_dec_strict(x_dec)?;
        let y = parse_fr_dec_strict(y_dec)?;
        let pt = Self { x, y };
        if !pt.is_on_curve() {
            return Err(format!("BabyJubJub point ({}, {}) not on curve", x_dec, y_dec));
        }
        Ok(pt)
    }

    pub fn to_dec_strings(&self) -> (String, String) {
        (fr_to_dec(&self.x), fr_to_dec(&self.y))
    }

    #[inline]
    pub fn is_on_curve(&self) -> bool {
        let a = Fr::from(BJ_A_U64);
        let d = Fr::from(BJ_D_U64);
        let x2 = self.x.square();
        let y2 = self.y.square();
        a * x2 + y2 == Fr::one() + d * x2 * y2
    }

    #[inline]
    pub fn neg(&self) -> Self {
        Self { x: -self.x, y: self.y }
    }

    #[inline]
    pub fn to_extended(&self) -> BjExtended {
        BjExtended { x: self.x, y: self.y, t: self.x * self.y, z: Fr::one() }
    }

    pub fn scalar_mul_biguint(&self, s: &num_bigint::BigUint) -> Self {
        let mut acc = BjExtended::identity();
        let mut base = self.to_extended();
        for i in 0..s.bits() {
            if s.bit(i) {
                acc = acc.add(&base);
            }
            base = base.add(&base);
        }
        acc.to_affine()
    }

    pub fn scalar_mul_u64(&self, s: u64) -> Self {
        self.scalar_mul_biguint(&num_bigint::BigUint::from(s))
    }
}

impl BjExtended {
    #[inline]
    pub fn identity() -> Self {
        Self { x: Fr::zero(), y: Fr::one(), t: Fr::zero(), z: Fr::one() }
    }

    #[inline]
    pub fn neg(&self) -> Self {
        Self { x: -self.x, y: self.y, t: -self.t, z: self.z }
    }

    #[inline]
    pub fn add(&self, other: &Self) -> Self {
        let a_coeff = Fr::from(BJ_A_U64);
        let d_coeff = Fr::from(BJ_D_U64);
        let a = self.x * other.x;
        let b = self.y * other.y;
        let c = d_coeff * self.t * other.t;
        let d = self.z * other.z;
        let e = (self.x + self.y) * (other.x + other.y) - a - b;
        let f = d - c;
        let g = d + c;
        let h = b - a_coeff * a;
        Self { x: e * f, y: g * h, t: e * h, z: f * g }
    }

    #[inline]
    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    #[inline]
    pub fn to_affine(&self) -> BjAffine {
        let z_inv = self.z.inverse().expect("non-zero Z");
        BjAffine { x: self.x * z_inv, y: self.y * z_inv }
    }
}

pub fn pedersen_commit_big(g: &BjAffine, h: &BjAffine, value: u64, blinding: &num_bigint::BigUint) -> BjAffine {
    let vg = g.scalar_mul_u64(value);
    let rh = h.scalar_mul_biguint(blinding);
    vg.to_extended().add(&rh.to_extended()).to_affine()
}
