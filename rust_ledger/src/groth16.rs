//! Native Rust `ark-bn254` snarkjs-compatible Groth16 single & cross-relation batch pairing verifier.

use crate::babyjub::parse_fr_dec_strict;
use ark_bn254::{Bn254, Fq, Fq12, Fq2, Fr, G1Affine, G1Projective, G2Affine};
use ark_ec::{pairing::Pairing, AffineRepr, CurveGroup, VariableBaseMSM};
use ark_ff::{Field, One, PrimeField, Zero};
use rand::{RngCore, SeedableRng};
use rand_chacha::ChaCha20Rng;
use serde::Deserialize;
use std::collections::HashMap;
use std::fs;
use std::path::Path;
use std::str::FromStr;
use std::sync::Arc;

pub type G1Prepared = <Bn254 as Pairing>::G1Prepared;
pub type G2Prepared = <Bn254 as Pairing>::G2Prepared;

#[derive(Debug, Deserialize)]
pub struct SnarkjsVkJson {
    pub protocol: String,
    pub curve: String,
    #[serde(rename = "nPublic")]
    pub n_public: usize,
    pub vk_alpha_1: Vec<String>,
    pub vk_beta_2: Vec<Vec<String>>,
    pub vk_gamma_2: Vec<Vec<String>>,
    pub vk_delta_2: Vec<Vec<String>>,
    #[serde(rename = "IC")]
    pub ic: Vec<Vec<String>>,
}

#[derive(Debug, Clone, Deserialize)]
pub struct SnarkjsProofJson {
    pub pi_a: Vec<String>,
    pub pi_b: Vec<Vec<String>>,
    pub pi_c: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct PreparedRelationVk {
    pub relation: String,
    pub n_public: usize,
    pub alpha_g1_beta_g2: Fq12,
    pub gamma_g2_prepared: G2Prepared,
    pub delta_g2_prepared: G2Prepared,
    pub ic: Vec<G1Affine>,
}

#[derive(Debug, Clone)]
pub struct ParsedProof {
    pub a: G1Affine,
    pub b: G2Affine,
    pub c: G1Affine,
}

#[derive(Debug, Clone)]
pub struct BatchItem {
    pub relation: String,
    pub proof: ParsedProof,
    pub public_inputs: Vec<Fr>,
}

fn parse_fq_dec_strict(s: &str) -> Result<Fq, String> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("non-decimal Fq: {}", s));
    }
    if s.len() > 1 && s.starts_with('0') {
        return Err(format!("non-canonical Fq: {}", s));
    }
    let bi = num_bigint::BigUint::parse_bytes(s.as_bytes(), 10)
        .ok_or_else(|| format!("BigUint Fq parse failed: {}", s))?;
    let modulus = num_bigint::BigUint::from_bytes_le(&ark_ff::BigInteger::to_bytes_le(&Fq::MODULUS));
    if bi >= modulus {
        return Err(format!("Fq >= modulus: {}", s));
    }
    Fq::from_str(s).map_err(|_| format!("ark Fq parse failed: {}", s))
}

fn parse_g1(coords: &[String]) -> Result<G1Affine, String> {
    if coords.len() < 2 {
        return Err("G1 requires >= 2 coords".into());
    }
    if coords.len() >= 3 && coords[2] == "0" {
        return Ok(G1Affine::zero());
    }
    let pt = G1Affine::new_unchecked(parse_fq_dec_strict(&coords[0])?, parse_fq_dec_strict(&coords[1])?);
    if !pt.is_on_curve() || !pt.is_in_correct_subgroup_assuming_on_curve() {
        return Err("G1 point invalid".into());
    }
    Ok(pt)
}

fn parse_g2(coords: &[Vec<String>]) -> Result<G2Affine, String> {
    if coords.len() < 2 || coords[0].len() != 2 || coords[1].len() != 2 {
        return Err("G2 requires 2 Fq2 coords".into());
    }
    if coords.len() >= 3 && coords[2].len() == 2 && coords[2][0] == "0" && coords[2][1] == "0" {
        return Ok(G2Affine::zero());
    }
    let x = Fq2::new(parse_fq_dec_strict(&coords[0][0])?, parse_fq_dec_strict(&coords[0][1])?);
    let y = Fq2::new(parse_fq_dec_strict(&coords[1][0])?, parse_fq_dec_strict(&coords[1][1])?);
    let pt = G2Affine::new_unchecked(x, y);
    if !pt.is_on_curve() || !pt.is_in_correct_subgroup_assuming_on_curve() {
        return Err("G2 point invalid".into());
    }
    Ok(pt)
}

impl PreparedRelationVk {
    pub fn from_file(relation: impl Into<String>, path: &Path) -> Result<Self, String> {
        let raw = fs::read_to_string(path).map_err(|e| format!("read VK {}: {}", path.display(), e))?;
        let vk: SnarkjsVkJson = serde_json::from_str(&raw).map_err(|e| format!("parse VK: {}", e))?;
        if vk.protocol != "groth16" || (vk.curve != "bn128" && vk.curve != "bn254") {
            return Err("unsupported VK".into());
        }
        if vk.ic.len() != vk.n_public + 1 {
            return Err("IC length mismatch".into());
        }
        let alpha_g1 = parse_g1(&vk.vk_alpha_1)?;
        let beta_g2 = parse_g2(&vk.vk_beta_2)?;
        let gamma_g2 = parse_g2(&vk.vk_gamma_2)?;
        let delta_g2 = parse_g2(&vk.vk_delta_2)?;
        let mut ic = Vec::with_capacity(vk.ic.len());
        for pt in &vk.ic {
            ic.push(parse_g1(pt)?);
        }
        Ok(Self {
            relation: relation.into(),
            n_public: vk.n_public,
            alpha_g1_beta_g2: Bn254::pairing(alpha_g1, beta_g2).0,
            gamma_g2_prepared: G2Prepared::from(gamma_g2),
            delta_g2_prepared: G2Prepared::from(delta_g2),
            ic,
        })
    }
}

impl ParsedProof {
    pub fn from_file(path: &Path) -> Result<Self, String> {
        let raw = fs::read_to_string(path).map_err(|e| format!("read proof {}: {}", path.display(), e))?;
        let pj: SnarkjsProofJson = serde_json::from_str(&raw).map_err(|e| format!("parse proof: {}", e))?;
        Ok(Self {
            a: parse_g1(&pj.pi_a)?,
            b: parse_g2(&pj.pi_b)?,
            c: parse_g1(&pj.pi_c)?,
        })
    }
}

pub fn parse_public_file(path: &Path) -> Result<(Vec<String>, Vec<Fr>), String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("read public {}: {}", path.display(), e))?;
    let strs: Vec<String> = serde_json::from_str(&raw).map_err(|e| format!("parse public: {}", e))?;
    let mut frs = Vec::with_capacity(strs.len());
    for s in &strs {
        frs.push(parse_fr_dec_strict(s)?);
    }
    Ok((strs, frs))
}

pub fn verify_single(vk: &PreparedRelationVk, proof: &ParsedProof, public_inputs: &[Fr]) -> bool {
    if public_inputs.len() != vk.n_public {
        return false;
    }
    let mut l_proj = vk.ic[0].into_group();
    if !public_inputs.is_empty() {
        l_proj += G1Projective::msm_unchecked(&vk.ic[1..], public_inputs);
    }
    let g1_prep: [G1Prepared; 3] = [
        G1Prepared::from(-proof.a),
        G1Prepared::from(l_proj.into_affine()),
        G1Prepared::from(proof.c),
    ];
    let g2_prep: [G2Prepared; 3] = [
        G2Prepared::from(proof.b),
        vk.gamma_g2_prepared.clone(),
        vk.delta_g2_prepared.clone(),
    ];
    let ml = Bn254::multi_miller_loop(g1_prep, g2_prep);
    match Bn254::final_exponentiation(ml) {
        Some(fe) => fe.0 * vk.alpha_g1_beta_g2 == Fq12::one(),
        None => false,
    }
}

/// Cross-relation randomized batch verification in ONE multi-Miller loop and ONE Final Exponentiation.
pub fn verify_batch_single_fe(
    vks: &HashMap<String, Arc<PreparedRelationVk>>,
    items: &[BatchItem],
) -> bool {
    if items.is_empty() {
        return true;
    }
    if items.len() == 1 {
        let it = &items[0];
        return vks
            .get(&it.relation)
            .map(|vk| verify_single(vk, &it.proof, &it.public_inputs))
            .unwrap_or(false);
    }
    let mut rng = ChaCha20Rng::from_entropy();
    let mut weights = Vec::with_capacity(items.len());
    let mut rel_groups: HashMap<&str, Vec<(usize, Fr)>> = HashMap::new();
    for (idx, it) in items.iter().enumerate() {
        let vk = match vks.get(&it.relation) {
            Some(v) => v,
            None => return false,
        };
        if it.public_inputs.len() != vk.n_public {
            return false;
        }
        let w = ((rng.next_u64() as u128) << 64) | (rng.next_u64() as u128);
        let rho = if w == 0 { Fr::one() } else { Fr::from(w) };
        weights.push(rho);
        rel_groups.entry(it.relation.as_str()).or_default().push((idx, rho));
    }

    let n_rels = rel_groups.len();
    let mut g1_preps: Vec<G1Prepared> = Vec::with_capacity(items.len() + 2 * n_rels);
    let mut g2_preps: Vec<G2Prepared> = Vec::with_capacity(items.len() + 2 * n_rels);

    let mut neg_rho_a = Vec::with_capacity(items.len());
    for (idx, it) in items.iter().enumerate() {
        neg_rho_a.push((-it.proof.a).into_group() * weights[idx]);
    }
    let neg_rho_a_aff = G1Projective::normalize_batch(&neg_rho_a);
    for (idx, it) in items.iter().enumerate() {
        g1_preps.push(G1Prepared::from(neg_rho_a_aff[idx]));
        g2_preps.push(G2Prepared::from(it.proof.b));
    }

    let mut gt_target = Fq12::one();
    let mut rel_g1_proj = Vec::with_capacity(2 * n_rels);
    let mut rel_g2_preps = Vec::with_capacity(2 * n_rels);
    for (rel_name, group) in rel_groups {
        let vk = &vks[rel_name];
        let mut s_ic = vec![Fr::zero(); vk.n_public + 1];
        let mut c_bases = Vec::with_capacity(group.len());
        let mut c_scalars = Vec::with_capacity(group.len());
        for (idx, rho) in group {
            let it = &items[idx];
            s_ic[0] += rho;
            for (i, pv) in it.public_inputs.iter().enumerate() {
                s_ic[i + 1] += rho * pv;
            }
            c_bases.push(it.proof.c);
            c_scalars.push(rho);
        }
        rel_g1_proj.push(G1Projective::msm_unchecked(&vk.ic, &s_ic));
        rel_g1_proj.push(G1Projective::msm_unchecked(&c_bases, &c_scalars));
        rel_g2_preps.push(vk.gamma_g2_prepared.clone());
        rel_g2_preps.push(vk.delta_g2_prepared.clone());
        gt_target *= vk.alpha_g1_beta_g2.pow(s_ic[0].into_bigint());
    }
    let rel_g1_aff = G1Projective::normalize_batch(&rel_g1_proj);
    for (p1, p2) in rel_g1_aff.into_iter().zip(rel_g2_preps.into_iter()) {
        g1_preps.push(G1Prepared::from(p1));
        g2_preps.push(p2);
    }

    let ml = Bn254::multi_miller_loop(g1_preps, g2_preps);
    match Bn254::final_exponentiation(ml) {
        Some(fe) => fe.0 * gt_target == Fq12::one(),
        None => false,
    }
}
