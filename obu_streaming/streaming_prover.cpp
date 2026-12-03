// PERC Combination B (B4): Zero-full-mmap Streaming Groth16 Prover
// Features:
//   - Zero mmap on .zkey and .wtns (strict sequential pread + posix_fadvise)
//   - Zero 32 MiB FFT root table (on-the-fly twiddles + 64 KiB small-stage cache)
//   - Dual-mode QAP/NTT memory manager:
//       * In-RAM mode for domainSize <= 2^16 (<= 6 MiB eval buffers)
//       * 1-Buffer out-of-core unlinked page-cache spill for domainSize >= 2^17
//         (fits even legacy 223.56 MiB / 362k R1CS .zkey strictly under 64 MiB RLIMIT_AS!)
//   - Single-pass chunked streaming Pippenger MSM (zero 40 MiB slicedScalars array)
//   - Small-stack POSIX pthread pool (256 KiB worker stacks instead of 8 MiB default)
//   - Compatible with official snarkjs groth16 verify

#include <algorithm>
#include <atomic>
#include <cerrno>
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <fstream>
#include <functional>
#include <gmp.h>
#include <iostream>
#include <pthread.h>
#include <sstream>
#include <stdexcept>
#include <string>
#include <sys/stat.h>
#include <unistd.h>
#include <unordered_map>
#include <vector>

#ifdef __linux__
#include <malloc.h>
#include <sys/random.h>
#include <sys/resource.h>
#endif

#ifdef __APPLE__
#include <sys/resource.h>
#endif

#include "alt_bn128.hpp"

namespace {

// ---------------------------------------------------------------------------
// Secure OS randomness without libsodium dependency
// ---------------------------------------------------------------------------
void fill_random_bytes(void *buf, size_t len) {
#ifdef __APPLE__
    arc4random_buf(buf, len);
#elif defined(__linux__)
    uint8_t *p = static_cast<uint8_t *>(buf);
    size_t got = 0;
    while (got < len) {
        ssize_t r = getrandom(p + got, len - got, 0);
        if (r < 0) {
            if (errno == EINTR) continue;
            break;
        }
        got += static_cast<size_t>(r);
    }
    if (got == len) return;
    int fd = open("/dev/urandom", O_RDONLY);
    if (fd < 0) throw std::runtime_error("Cannot open /dev/urandom");
    while (got < len) {
        ssize_t r = read(fd, p + got, len - got);
        if (r <= 0) {
            if (r < 0 && errno == EINTR) continue;
            close(fd);
            throw std::runtime_error("Short read from /dev/urandom");
        }
        got += static_cast<size_t>(r);
    }
    close(fd);
#else
    int fd = open("/dev/urandom", O_RDONLY);
    if (fd < 0) throw std::runtime_error("Cannot open /dev/urandom");
    uint8_t *p = static_cast<uint8_t *>(buf);
    size_t got = 0;
    while (got < len) {
        ssize_t r = read(fd, p + got, len - got);
        if (r <= 0) {
            if (r < 0 && errno == EINTR) continue;
            close(fd);
            throw std::runtime_error("Short read from /dev/urandom");
        }
        got += static_cast<size_t>(r);
    }
    close(fd);
#endif
}

// ---------------------------------------------------------------------------
// Strict pread / pwrite helpers (ZERO mmap)
// ---------------------------------------------------------------------------
void pread_exact(int fd, void *buf, size_t n, off_t off) {
    uint8_t *p = static_cast<uint8_t *>(buf);
    size_t done = 0;
    while (done < n) {
        ssize_t r = pread(fd, p + done, n - done, off + static_cast<off_t>(done));
        if (r < 0) {
            if (errno == EINTR) continue;
            throw std::runtime_error(std::string("pread failed: ") + std::strerror(errno));
        }
        if (r == 0) {
            throw std::runtime_error("Unexpected EOF in pread");
        }
        done += static_cast<size_t>(r);
    }
}

void pwrite_exact(int fd, const void *buf, size_t n, off_t off) {
    const uint8_t *p = static_cast<const uint8_t *>(buf);
    size_t done = 0;
    while (done < n) {
        ssize_t w = pwrite(fd, p + done, n - done, off + static_cast<off_t>(done));
        if (w < 0) {
            if (errno == EINTR) continue;
            throw std::runtime_error(std::string("pwrite failed: ") + std::strerror(errno));
        }
        done += static_cast<size_t>(w);
    }
}

void advise_seq(int fd, off_t off, size_t len) {
#ifdef __linux__
    posix_fadvise(fd, off, static_cast<off_t>(len), POSIX_FADV_SEQUENTIAL);
#else
    (void)fd; (void)off; (void)len;
#endif
}

void advise_dontneed(int fd, off_t off, size_t len) {
#ifdef __linux__
    posix_fadvise(fd, off, static_cast<off_t>(len), POSIX_FADV_DONTNEED);
#else
    (void)fd; (void)off; (void)len;
#endif
}

void trim_heap() {
#ifdef __linux__
    malloc_trim(0);
#endif
}

int open_unlinked_temp() {
    char tmpl[] = "/tmp/perc_sp_XXXXXX";
    int fd = mkstemp(tmpl);
    if (fd < 0) {
        throw std::runtime_error(std::string("mkstemp failed: ") + std::strerror(errno));
    }
    unlink(tmpl);
    return fd;
}

uint32_t read_u32le(int fd, off_t &off) {
    uint8_t b[4];
    pread_exact(fd, b, 4, off);
    off += 4;
    return static_cast<uint32_t>(b[0]) |
           (static_cast<uint32_t>(b[1]) << 8) |
           (static_cast<uint32_t>(b[2]) << 16) |
           (static_cast<uint32_t>(b[3]) << 24);
}

uint64_t read_u64le(int fd, off_t &off) {
    uint8_t b[8];
    pread_exact(fd, b, 8, off);
    off += 8;
    uint64_t v = 0;
    for (int i = 0; i < 8; ++i) v |= static_cast<uint64_t>(b[i]) << (8 * i);
    return v;
}

// ---------------------------------------------------------------------------
// Memory telemetry helper
// ---------------------------------------------------------------------------
struct MemStats {
    uint64_t vm_peak_kb = 0;
    uint64_t vm_rss_kb = 0;
    uint64_t max_rss_kb = 0;
};

MemStats read_mem_stats() {
    MemStats s;
#ifdef __linux__
    std::ifstream in("/proc/self/status");
    std::string line;
    while (std::getline(in, line)) {
        if (line.rfind("VmPeak:", 0) == 0) {
            std::sscanf(line.c_str() + 7, "%llu", reinterpret_cast<unsigned long long *>(&s.vm_peak_kb));
        } else if (line.rfind("VmRSS:", 0) == 0) {
            std::sscanf(line.c_str() + 6, "%llu", reinterpret_cast<unsigned long long *>(&s.vm_rss_kb));
        } else if (line.rfind("VmHWM:", 0) == 0) {
            std::sscanf(line.c_str() + 6, "%llu", reinterpret_cast<unsigned long long *>(&s.max_rss_kb));
        }
    }
#elif defined(__APPLE__)
    struct rusage ru;
    if (getrusage(RUSAGE_SELF, &ru) == 0) {
        s.max_rss_kb = static_cast<uint64_t>(ru.ru_maxrss) / 1024ULL;
        s.vm_rss_kb = s.max_rss_kb;
        s.vm_peak_kb = s.max_rss_kb;
    }
#endif
    return s;
}

// ---------------------------------------------------------------------------
// Small-stack POSIX thread pool (256 KiB per worker stack!)
// Avoids Linux default 8 MiB per-thread virtual stack bloat under RLIMIT_AS=64 MiB.
// ---------------------------------------------------------------------------
class SmallPool {
    uint32_t nThreads;
    std::vector<pthread_t> workers;
    pthread_mutex_t mtx;
    pthread_cond_t cv_start;
    pthread_cond_t cv_done;
    bool stopping = false;
    uint64_t generation = 0;
    uint32_t active_done = 0;
    uint64_t cur_n = 0;
    std::function<void(uint64_t, uint64_t, uint32_t)> cur_fn;

    struct WorkerArg {
        SmallPool *pool;
        uint32_t tid;
    };
    std::vector<WorkerArg> args;

    static void *worker_main(void *p) {
        auto *a = static_cast<WorkerArg *>(p);
        a->pool->worker_loop(a->tid);
        return nullptr;
    }

    void worker_loop(uint32_t tid) {
        uint64_t my_gen = 0;
        for (;;) {
            pthread_mutex_lock(&mtx);
            while (!stopping && generation == my_gen) {
                pthread_cond_wait(&cv_start, &mtx);
            }
            if (stopping) {
                pthread_mutex_unlock(&mtx);
                return;
            }
            my_gen = generation;
            uint64_t n = cur_n;
            auto fn = cur_fn;
            pthread_mutex_unlock(&mtx);

            uint64_t begin = (n * tid) / nThreads;
            uint64_t end = (n * (tid + 1)) / nThreads;
            if (begin < end) {
                fn(begin, end, tid);
            }

            pthread_mutex_lock(&mtx);
            active_done++;
            if (active_done == nThreads - 1) {
                pthread_cond_signal(&cv_done);
            }
            pthread_mutex_unlock(&mtx);
        }
    }

public:
    explicit SmallPool(uint32_t threads) : nThreads(std::max<uint32_t>(1, threads)) {
        pthread_mutex_init(&mtx, nullptr);
        pthread_cond_init(&cv_start, nullptr);
        pthread_cond_init(&cv_done, nullptr);
        if (nThreads > 1) {
            workers.resize(nThreads - 1);
            args.resize(nThreads - 1);
            pthread_attr_t attr;
            pthread_attr_init(&attr);
            size_t stack_sz = 256 * 1024;
#ifdef PTHREAD_STACK_MIN
            if (stack_sz < static_cast<size_t>(PTHREAD_STACK_MIN)) {
                stack_sz = static_cast<size_t>(PTHREAD_STACK_MIN);
            }
#endif
            // Round up to 64 KiB multiple
            stack_sz = (stack_sz + 65535) & ~size_t(65535);
            pthread_attr_setstacksize(&attr, stack_sz);
            for (uint32_t i = 0; i < nThreads - 1; ++i) {
                args[i] = {this, i + 1};
                int rc = pthread_create(&workers[i], &attr, &SmallPool::worker_main, &args[i]);
                if (rc != 0) {
                    pthread_attr_destroy(&attr);
                    throw std::runtime_error("pthread_create failed: " + std::to_string(rc));
                }
            }
            pthread_attr_destroy(&attr);
        }
    }

    ~SmallPool() {
        if (nThreads > 1) {
            pthread_mutex_lock(&mtx);
            stopping = true;
            pthread_cond_broadcast(&cv_start);
            pthread_mutex_unlock(&mtx);
            for (auto &t : workers) {
                pthread_join(t, nullptr);
            }
        }
        pthread_cond_destroy(&cv_done);
        pthread_cond_destroy(&cv_start);
        pthread_mutex_destroy(&mtx);
    }

    uint32_t num_threads() const { return nThreads; }

    template <typename Func>
    void parallel_for(uint64_t n, Func &&fn) {
        if (n == 0) return;
        if (nThreads == 1 || n < 2) {
            fn(0, n, 0);
            return;
        }
        pthread_mutex_lock(&mtx);
        cur_n = n;
        cur_fn = fn;
        active_done = 0;
        generation++;
        pthread_cond_broadcast(&cv_start);
        pthread_mutex_unlock(&mtx);

        uint64_t begin = 0;
        uint64_t end = n / nThreads;
        if (begin < end) {
            fn(begin, end, 0);
        }

        pthread_mutex_lock(&mtx);
        while (active_done < nThreads - 1) {
            pthread_cond_wait(&cv_done, &mtx);
        }
        cur_fn = nullptr;
        pthread_mutex_unlock(&mtx);
    }
};

// ---------------------------------------------------------------------------
// Binary .zkey & .wtns Section Index
// ---------------------------------------------------------------------------
struct SectionLoc {
    off_t offset = 0;
    uint64_t size = 0;
};

struct ZKeyIndex {
    int fd = -1;
    std::unordered_map<uint32_t, SectionLoc> sections;
    uint32_t nVars = 0;
    uint32_t nPublic = 0;
    uint32_t domainSize = 0;
    uint64_t nCoefs = 0;
    AltBn128::G1PointAffine vk_alpha1;
    AltBn128::G1PointAffine vk_beta1;
    AltBn128::G2PointAffine vk_beta2;
    AltBn128::G2PointAffine vk_gamma2;
    AltBn128::G1PointAffine vk_delta1;
    AltBn128::G2PointAffine vk_delta2;

    ~ZKeyIndex() {
        if (fd >= 0) close(fd);
    }
};

bool check_bn254_r(const uint8_t prime_le[32]) {
    mpz_t got, expected;
    mpz_init(got);
    mpz_init(expected);
    mpz_import(got, 32, -1, 1, -1, 0, prime_le);
    mpz_set_str(expected, "21888242871839275222246405745257275088548364400416034343698204186575808495617", 10);
    bool ok = (mpz_cmp(got, expected) == 0);
    mpz_clear(got);
    mpz_clear(expected);
    return ok;
}

ZKeyIndex open_zkey(const std::string &path) {
    ZKeyIndex idx;
    idx.fd = open(path.c_str(), O_RDONLY);
    if (idx.fd < 0) {
        throw std::runtime_error("Cannot open zkey " + path + ": " + std::strerror(errno));
    }
    struct stat st;
    if (fstat(idx.fd, &st) != 0) {
        throw std::runtime_error("fstat zkey failed");
    }
    uint64_t file_size = static_cast<uint64_t>(st.st_size);
    char magic[4];
    pread_exact(idx.fd, magic, 4, 0);
    if (std::memcmp(magic, "zkey", 4) != 0) {
        throw std::runtime_error("Invalid zkey magic");
    }
    off_t off = 4;
    uint32_t version = read_u32le(idx.fd, off);
    if (version > 1) {
        throw std::runtime_error("Unsupported zkey version: " + std::to_string(version));
    }
    uint32_t nSections = read_u32le(idx.fd, off);
    for (uint32_t i = 0; i < nSections; ++i) {
        uint32_t sType = read_u32le(idx.fd, off);
        uint64_t sSize = read_u64le(idx.fd, off);
        if (static_cast<uint64_t>(off) + sSize > file_size) {
            throw std::runtime_error("Corrupt zkey section bounds");
        }
        idx.sections[sType] = {off, sSize};
        off += static_cast<off_t>(sSize);
    }

    auto require_sec = [&](uint32_t id) -> SectionLoc {
        auto it = idx.sections.find(id);
        if (it == idx.sections.end()) {
            throw std::runtime_error("Missing zkey section " + std::to_string(id));
        }
        return it->second;
    };

    // Section 1: protocol
    SectionLoc s1 = require_sec(1);
    off = s1.offset;
    uint32_t proto = read_u32le(idx.fd, off);
    if (proto != 1) {
        throw std::runtime_error("zkey is not Groth16 (protocol=" + std::to_string(proto) + ")");
    }

    // Section 2: header
    SectionLoc s2 = require_sec(2);
    off = s2.offset;
    uint32_t n8q = read_u32le(idx.fd, off);
    if (n8q != 32) throw std::runtime_error("Unsupported n8q=" + std::to_string(n8q));
    off += n8q; // skip qPrime
    uint32_t n8r = read_u32le(idx.fd, off);
    if (n8r != 32) throw std::runtime_error("Unsupported n8r=" + std::to_string(n8r));
    uint8_t rPrime[32];
    pread_exact(idx.fd, rPrime, 32, off);
    off += 32;
    if (!check_bn254_r(rPrime)) throw std::runtime_error("zkey curve is not BN254");

    idx.nVars = read_u32le(idx.fd, off);
    idx.nPublic = read_u32le(idx.fd, off);
    idx.domainSize = read_u32le(idx.fd, off);

    static_assert(sizeof(AltBn128::G1PointAffine) == 64, "G1PointAffine must be 64 bytes");
    static_assert(sizeof(AltBn128::G2PointAffine) == 128, "G2PointAffine must be 128 bytes");
    static_assert(sizeof(AltBn128::FrElement) == 32, "FrElement must be 32 bytes");

    pread_exact(idx.fd, &idx.vk_alpha1, 64, off); off += 64;
    pread_exact(idx.fd, &idx.vk_beta1, 64, off); off += 64;
    pread_exact(idx.fd, &idx.vk_beta2, 128, off); off += 128;
    pread_exact(idx.fd, &idx.vk_gamma2, 128, off); off += 128;
    pread_exact(idx.fd, &idx.vk_delta1, 64, off); off += 64;
    pread_exact(idx.fd, &idx.vk_delta2, 128, off); off += 128;

    SectionLoc s4 = require_sec(4);
    if (s4.size < 4) throw std::runtime_error("Section 4 too short");
    idx.nCoefs = (s4.size - 4) / 44;

    // Validate sections 5..9 exist
    for (uint32_t sid : {5u, 6u, 7u, 8u, 9u}) {
        require_sec(sid);
    }

    return idx;
}

struct WtnsIndex {
    int fd = -1;
    uint32_t nVars = 0;
    off_t data_offset = 0;

    ~WtnsIndex() {
        if (fd >= 0) close(fd);
    }
};

WtnsIndex open_wtns(const std::string &path) {
    WtnsIndex w;
    w.fd = open(path.c_str(), O_RDONLY);
    if (w.fd < 0) {
        throw std::runtime_error("Cannot open wtns " + path + ": " + std::strerror(errno));
    }
    struct stat st;
    if (fstat(w.fd, &st) != 0) throw std::runtime_error("fstat wtns failed");
    uint64_t file_size = static_cast<uint64_t>(st.st_size);

    char magic[4];
    pread_exact(w.fd, magic, 4, 0);
    if (std::memcmp(magic, "wtns", 4) != 0) throw std::runtime_error("Invalid wtns magic");
    off_t off = 4;
    uint32_t version = read_u32le(w.fd, off);
    if (version > 2) throw std::runtime_error("Unsupported wtns version");
    uint32_t nSections = read_u32le(w.fd, off);

    SectionLoc s1{}, s2{};
    bool has1 = false, has2 = false;
    for (uint32_t i = 0; i < nSections; ++i) {
        uint32_t sType = read_u32le(w.fd, off);
        uint64_t sSize = read_u64le(w.fd, off);
        if (static_cast<uint64_t>(off) + sSize > file_size) {
            throw std::runtime_error("Corrupt wtns section bounds");
        }
        if (sType == 1) { s1 = {off, sSize}; has1 = true; }
        if (sType == 2) { s2 = {off, sSize}; has2 = true; }
        off += static_cast<off_t>(sSize);
    }
    if (!has1 || !has2) throw std::runtime_error("Missing wtns section 1 or 2");

    off = s1.offset;
    uint32_t n8 = read_u32le(w.fd, off);
    if (n8 != 32) throw std::runtime_error("Unsupported wtns n8");
    uint8_t prime[32];
    pread_exact(w.fd, prime, 32, off);
    off += 32;
    if (!check_bn254_r(prime)) throw std::runtime_error("wtns curve is not BN254");
    w.nVars = read_u32le(w.fd, off);
    if (s2.size < static_cast<uint64_t>(w.nVars) * 32ULL) {
        throw std::runtime_error("wtns section 2 too short");
    }
    w.data_offset = s2.offset;
    return w;
}

// ---------------------------------------------------------------------------
// Zero-Root-Table Low-Memory Radix-2 Cooley-Tukey NTT (~65 KiB total RAM!)
// Exact mathematical match to ffiasm/c/fft.cpp (same nqr & root-of-unity).
// ---------------------------------------------------------------------------
class LowMemNTT {
    using Fr = AltBn128::Engine::Fr;
    using Elem = AltBn128::FrElement;
    Fr &fr;
    uint32_t maxS;
    std::vector<Elem> stageRoot; // stageRoot[s] = primitive 2^s-th root of unity
    std::vector<Elem> powTwoInv; // powTwoInv[s] = (2^-1)^s
    static constexpr uint32_t SMALL_LOG = 12; // half <= 2048 -> 64 KiB table
    uint32_t smallLogActual = 0;
    std::vector<Elem> smallTwiddles; // powers of stageRoot[smallLogActual]

    static inline uint32_t bit_rev(uint32_t x, uint32_t bits) {
        x = ((x & 0x55555555u) << 1) | ((x >> 1) & 0x55555555u);
        x = ((x & 0x33333333u) << 2) | ((x >> 2) & 0x33333333u);
        x = ((x & 0x0F0F0F0Fu) << 4) | ((x >> 4) & 0x0F0F0F0Fu);
        x = ((x & 0x00FF00FFu) << 8) | ((x >> 8) & 0x00FF00FFu);
        x = (x << 16) | (x >> 16);
        return x >> (32 - bits);
    }

public:
    static uint32_t ilog2(uint64_t n) {
        uint32_t r = 0;
        while (n > 1) { n >>= 1; ++r; }
        return r;
    }

    LowMemNTT(Fr &_fr, uint64_t domainSize) : fr(_fr) {
        uint32_t domainPow = ilog2(domainSize);
        maxS = domainPow + 1;

        mpz_t m_qm1d2, m_q, m_nqr, m_aux;
        mpz_init(m_qm1d2);
        mpz_init(m_q);
        mpz_init(m_nqr);
        mpz_init(m_aux);

        fr.toMpz(m_aux, fr.negOne());
        mpz_add_ui(m_q, m_aux, 1);
        mpz_fdiv_q_2exp(m_qm1d2, m_aux, 1);

        mpz_set_ui(m_nqr, 2);
        mpz_powm(m_aux, m_nqr, m_qm1d2, m_q);
        while (mpz_cmp_ui(m_aux, 1) == 0) {
            mpz_add_ui(m_nqr, m_nqr, 1);
            mpz_powm(m_aux, m_nqr, m_qm1d2, m_q);
        }

        uint32_t s = 1;
        mpz_set(m_aux, m_qm1d2);
        while (!mpz_tstbit(m_aux, 0) && s < maxS) {
            mpz_fdiv_q_2exp(m_aux, m_aux, 1);
            s++;
        }
        if (s < maxS) {
            mpz_clear(m_qm1d2); mpz_clear(m_q); mpz_clear(m_nqr); mpz_clear(m_aux);
            throw std::range_error("Domain size too big for BN254");
        }

        stageRoot.resize(maxS + 1);
        powTwoInv.resize(maxS + 1);

        fr.copy(stageRoot[0], fr.one());
        mpz_powm(m_aux, m_nqr, m_aux, m_q);
        fr.fromMpz(stageRoot[maxS], m_aux);
        for (uint32_t k = maxS; k > 1; --k) {
            fr.mul(stageRoot[k - 1], stageRoot[k], stageRoot[k]);
        }

        fr.copy(powTwoInv[0], fr.one());
        mpz_set_ui(m_aux, 2);
        mpz_invert(m_aux, m_aux, m_q);
        fr.fromMpz(powTwoInv[1], m_aux);
        for (uint32_t k = 2; k <= maxS; ++k) {
            fr.mul(powTwoInv[k], powTwoInv[k - 1], powTwoInv[1]);
        }

        mpz_clear(m_qm1d2);
        mpz_clear(m_q);
        mpz_clear(m_nqr);
        mpz_clear(m_aux);

        // Precompute small twiddle table (<= 64 KiB) for stages s <= smallLogActual
        smallLogActual = std::min<uint32_t>(SMALL_LOG, domainPow);
        uint32_t halfSmall = (smallLogActual >= 1) ? (1u << (smallLogActual - 1)) : 1u;
        smallTwiddles.resize(halfSmall);
        fr.copy(smallTwiddles[0], fr.one());
        if (smallLogActual >= 1) {
            for (uint32_t j = 1; j < halfSmall; ++j) {
                fr.mul(smallTwiddles[j], smallTwiddles[j - 1], stageRoot[smallLogActual]);
            }
        }
    }

    void fft(Elem *a, uint64_t n, SmallPool &pool) {
        if (n <= 1) return;
        uint32_t domainPow = ilog2(n);

        // Bit-reversal permutation
        pool.parallel_for(n, [&](uint64_t begin, uint64_t end, uint32_t) {
            Elem tmp;
            for (uint64_t i = begin; i < end; ++i) {
                uint32_t r = bit_rev(static_cast<uint32_t>(i), domainPow);
                if (i < r) {
                    fr.copy(tmp, a[i]);
                    fr.copy(a[i], a[r]);
                    fr.copy(a[r], tmp);
                }
            }
        });

        for (uint32_t s = 1; s <= domainPow; ++s) {
            uint64_t m = 1ULL << s;
            uint64_t half = m >> 1;
            uint64_t nBlocks = n / m;

            if (s <= smallLogActual) {
                uint32_t stride = 1u << (smallLogActual - s);
                pool.parallel_for(nBlocks, [&](uint64_t b0, uint64_t b1, uint32_t) {
                    Elem t, u;
                    for (uint64_t blk = b0; blk < b1; ++blk) {
                        uint64_t base = blk * m;
                        for (uint64_t j = 0; j < half; ++j) {
                            fr.mul(t, smallTwiddles[j * stride], a[base + j + half]);
                            fr.copy(u, a[base + j]);
                            fr.add(a[base + j], u, t);
                            fr.sub(a[base + j + half], u, t);
                        }
                    }
                });
            } else {
                // Parallelize across j in [0, half); compute w = omega_m^j0 once per thread!
                Elem omega = stageRoot[s];
                pool.parallel_for(half, [&](uint64_t j0, uint64_t j1, uint32_t) {
                    Elem w, t, u;
                    if (j0 == 0) {
                        fr.copy(w, fr.one());
                    } else {
                        fr.exp(w, omega, reinterpret_cast<uint8_t *>(&j0), sizeof(j0));
                    }
                    for (uint64_t j = j0; j < j1; ++j) {
                        for (uint64_t blk = 0; blk < nBlocks; ++blk) {
                            uint64_t idx = blk * m + j;
                            fr.mul(t, w, a[idx + half]);
                            fr.copy(u, a[idx]);
                            fr.add(a[idx], u, t);
                            fr.sub(a[idx + half], u, t);
                        }
                        fr.mul(w, w, omega);
                    }
                });
            }
        }
    }

    void ifft(Elem *a, uint64_t n, SmallPool &pool) {
        if (n <= 1) return;
        fft(a, n, pool);
        uint32_t domainPow = ilog2(n);
        Elem invN = powTwoInv[domainPow];
        uint64_t half = n >> 1;

        pool.parallel_for(half - 1, [&](uint64_t b0, uint64_t b1, uint32_t) {
            Elem tmp;
            for (uint64_t k = b0; k < b1; ++k) {
                uint64_t i = k + 1;
                uint64_t r = n - i;
                fr.copy(tmp, a[i]);
                fr.mul(a[i], a[r], invN);
                fr.mul(a[r], tmp, invN);
            }
        });
        fr.mul(a[0], a[0], invN);
        fr.mul(a[half], a[half], invN);
    }

    void coset_shift(Elem *a, uint64_t n, SmallPool &pool) {
        if (n <= 1) return;
        uint32_t domainPow = ilog2(n);
        Elem eta = stageRoot[domainPow + 1];
        pool.parallel_for(n, [&](uint64_t begin, uint64_t end, uint32_t) {
            Elem w;
            if (begin == 0) {
                fr.copy(w, fr.one());
            } else {
                fr.exp(w, eta, reinterpret_cast<uint8_t *>(&begin), sizeof(begin));
            }
            for (uint64_t i = begin; i < end; ++i) {
                fr.mul(a[i], a[i], w);
                fr.mul(w, w, eta);
            }
        });
    }

    void coset_eval(Elem *a, uint64_t n, SmallPool &pool) {
        ifft(a, n, pool);
        coset_shift(a, n, pool);
        fft(a, n, pool);
    }
};

// ---------------------------------------------------------------------------
// Single-Pass Chunked Streaming Pippenger MSM (Zero 40 MiB slicedScalars!)
// ---------------------------------------------------------------------------
inline uint32_t extract_bits_256(const uint64_t s[4], uint32_t bitStart, uint32_t width) {
    uint32_t limb = bitStart >> 6;
    uint32_t shift = bitStart & 63u;
    uint64_t lo = (limb < 4) ? (s[limb] >> shift) : 0ULL;
    if (shift + width > 64u && limb + 1 < 4) {
        lo |= (s[limb + 1] << (64u - shift));
    }
    return static_cast<uint32_t>(lo & ((1ULL << width) - 1ULL));
}

template <typename Curve>
void streaming_msm(
    Curve &G,
    typename Curve::Point &out,
    int zkey_fd,
    off_t sec_offset,
    uint64_t nPoints,
    const uint8_t *scalars,
    uint32_t forcedWindow,
    SmallPool &pool
) {
    using Point = typename Curve::Point;
    using PointAffine = typename Curve::PointAffine;

    if (nPoints == 0) {
        G.copy(out, G.zero());
        return;
    }

    uint32_t c = forcedWindow;
    if (c == 0) {
        if (nPoints < 4096) c = 8;
        else if (nPoints < 32768) c = 9;
        else c = 10; // G1: 1.625 MiB total, G2: 3.25 MiB total across ALL threads!
    }
    c = std::max<uint32_t>(4, std::min<uint32_t>(13, c));

    const uint32_t nChunks = (256u / c) + 1u; // guarantees final carry == 0
    const uint32_t nBuckets = 1u << (c - 1u);
    const int32_t signedLimit = static_cast<int32_t>(nBuckets);
    const int32_t fullBase = static_cast<int32_t>(1u << c);

    std::vector<Point> buckets(static_cast<size_t>(nChunks) * nBuckets);
    pool.parallel_for(nChunks, [&](uint64_t w0, uint64_t w1, uint32_t) {
        for (uint64_t w = w0; w < w1; ++w) {
            Point *wb = &buckets[w * nBuckets];
            for (uint32_t b = 0; b < nBuckets; ++b) {
                G.copy(wb[b], G.zero());
            }
        }
    });

    constexpr uint64_t CHUNK_PTS = 4096; // 256 KiB G1 / 512 KiB G2
    std::vector<PointAffine> chunkPts(CHUNK_PTS);
    std::vector<int16_t> chunkDigits(CHUNK_PTS * nChunks);
    std::vector<uint8_t> chunkActive(CHUNK_PTS);

    advise_seq(zkey_fd, sec_offset, static_cast<size_t>(nPoints) * sizeof(PointAffine));

    for (uint64_t base = 0; base < nPoints; base += CHUNK_PTS) {
        uint64_t cnt = std::min<uint64_t>(CHUNK_PTS, nPoints - base);
        pread_exact(
            zkey_fd,
            chunkPts.data(),
            static_cast<size_t>(cnt) * sizeof(PointAffine),
            sec_offset + static_cast<off_t>(base * sizeof(PointAffine))
        );

        // Slice chunk scalars into L2-resident chunkDigits (208 KiB)
        pool.parallel_for(cnt, [&](uint64_t i0, uint64_t i1, uint32_t) {
            for (uint64_t i = i0; i < i1; ++i) {
                uint64_t s[4];
                std::memcpy(s, scalars + (base + i) * 32ULL, 32);
                if ((s[0] | s[1] | s[2] | s[3]) == 0ULL || G.isZero(chunkPts[i])) {
                    chunkActive[i] = 0;
                    continue;
                }
                chunkActive[i] = 1;
                int32_t carry = 0;
                int16_t *dst = &chunkDigits[i * nChunks];
                for (uint32_t w = 0; w < nChunks; ++w) {
                    int32_t d = static_cast<int32_t>(extract_bits_256(s, w * c, c)) + carry;
                    if (d >= signedLimit) {
                        d -= fullBase;
                        carry = 1;
                    } else {
                        carry = 0;
                    }
                    dst[w] = static_cast<int16_t>(d);
                }
            }
        });

        // Accumulate into per-window buckets in parallel (zero contention!)
        pool.parallel_for(nChunks, [&](uint64_t w0, uint64_t w1, uint32_t) {
            for (uint64_t w = w0; w < w1; ++w) {
                Point *wb = &buckets[w * nBuckets];
                for (uint64_t i = 0; i < cnt; ++i) {
                    if (!chunkActive[i]) continue;
                    int16_t d = chunkDigits[i * nChunks + w];
                    if (d > 0) {
                        G.add(wb[d - 1], wb[d - 1], chunkPts[i]);
                    } else if (d < 0) {
                        G.sub(wb[-d - 1], wb[-d - 1], chunkPts[i]);
                    }
                }
            }
        });
    }

    advise_dontneed(zkey_fd, sec_offset, static_cast<size_t>(nPoints) * sizeof(PointAffine));

    // Free chunk buffers early
    chunkPts.clear(); chunkPts.shrink_to_fit();
    chunkDigits.clear(); chunkDigits.shrink_to_fit();
    chunkActive.clear(); chunkActive.shrink_to_fit();

    // Reduce each window's buckets in parallel
    std::vector<Point> windowSums(nChunks);
    pool.parallel_for(nChunks, [&](uint64_t w0, uint64_t w1, uint32_t) {
        for (uint64_t w = w0; w < w1; ++w) {
            Point *wb = &buckets[w * nBuckets];
            Point acc, running;
            G.copy(acc, wb[nBuckets - 1]);
            G.copy(running, acc);
            for (int32_t b = static_cast<int32_t>(nBuckets) - 2; b >= 0; --b) {
                G.add(running, running, wb[b]);
                G.add(acc, acc, running);
            }
            G.copy(windowSums[w], acc);
        }
    });

    // Combine windows from MSB to LSB
    G.copy(out, windowSums[nChunks - 1]);
    for (int32_t w = static_cast<int32_t>(nChunks) - 2; w >= 0; --w) {
        for (uint32_t b = 0; b < c; ++b) {
            G.dbl(out, out);
        }
        G.add(out, out, windowSums[w]);
    }
}

#pragma pack(push, 1)
struct RawCoef {
    uint32_t m;
    uint32_t c;
    uint32_t s;
    AltBn128::FrElement coef;
};
#pragma pack(pop)
static_assert(sizeof(RawCoef) == 44, "RawCoef must be 44 bytes");

// ---------------------------------------------------------------------------
// Full Streaming Groth16 Prove Routine
// ---------------------------------------------------------------------------
void run_streaming_prove(
    const std::string &zkeyPath,
    const std::string &wtnsPath,
    const std::string &proofPath,
    const std::string &publicPath,
    uint32_t nThreads,
    uint32_t forcedWindow,
    bool forceSpill,
    bool printStats
) {
    using Clock = std::chrono::steady_clock;
    auto t0 = Clock::now();

    AltBn128::Engine &E = AltBn128::Engine::engine;
    SmallPool pool(nThreads);

    ZKeyIndex zk = open_zkey(zkeyPath);
    WtnsIndex wt = open_wtns(wtnsPath);
    if (zk.nVars != wt.nVars) {
        throw std::invalid_argument(
            "Witness length mismatch: zkey nVars=" + std::to_string(zk.nVars) +
            " vs wtns nVars=" + std::to_string(wt.nVars));
    }

    const uint64_t N = zk.domainSize;
    const bool useSpill = forceSpill || (N > 65536ULL);

    // Load witness via pread (zero mmap)
    auto load_witness = [&](std::vector<AltBn128::FrElement> &wbuf) {
        wbuf.resize(zk.nVars);
        pread_exact(wt.fd, wbuf.data(), static_cast<size_t>(zk.nVars) * 32ULL, wt.data_offset);
    };

    std::vector<AltBn128::FrElement> wtns;
    load_witness(wtns);

    // Build public.json string while wtns is in memory
    std::string publicJson;
    {
        std::ostringstream oss;
        oss << "[";
        AltBn128::FrElement aux;
        for (uint32_t i = 1; i <= zk.nPublic; ++i) {
            if (i > 1) oss << ",";
            E.fr.toMontgomery(aux, wtns[i]);
            oss << "\"" << E.fr.toString(aux) << "\"";
        }
        oss << "]";
        publicJson = oss.str();
    }

    LowMemNTT ntt(E.fr, N);
    AltBn128::G1Point pih;
    AltBn128::G1Point pi_a, pib1, pi_c;
    AltBn128::G2Point pi_b;

    const SectionLoc sec4 = zk.sections.at(4);
    const SectionLoc sec5 = zk.sections.at(5);
    const SectionLoc sec6 = zk.sections.at(6);
    const SectionLoc sec7 = zk.sections.at(7);
    const SectionLoc sec8 = zk.sections.at(8);
    const SectionLoc sec9 = zk.sections.at(9);

    auto t_qap0 = Clock::now();

    if (!useSpill) {
        // -------------------------------------------------------------------
        // Fast In-RAM Mode (domainSize <= 2^16, eval arrays <= 6 MiB total)
        // -------------------------------------------------------------------
        std::vector<AltBn128::FrElement> a(N), b(N), c(N);
        pool.parallel_for(N, [&](uint64_t i0, uint64_t i1, uint32_t) {
            for (uint64_t i = i0; i < i1; ++i) {
                E.fr.copy(a[i], E.fr.zero());
                E.fr.copy(b[i], E.fr.zero());
            }
        });

        constexpr uint64_t COEF_CHUNK = 16384; // ~704 KiB
        std::vector<RawCoef> cbuf(COEF_CHUNK);
        advise_seq(zk.fd, sec4.offset, static_cast<size_t>(sec4.size));
        for (uint64_t base = 0; base < zk.nCoefs; base += COEF_CHUNK) {
            uint64_t cnt = std::min<uint64_t>(COEF_CHUNK, zk.nCoefs - base);
            pread_exact(
                zk.fd,
                cbuf.data(),
                static_cast<size_t>(cnt) * sizeof(RawCoef),
                sec4.offset + 4 + static_cast<off_t>(base * sizeof(RawCoef))
            );
            AltBn128::FrElement aux;
            for (uint64_t i = 0; i < cnt; ++i) {
                const RawCoef &rc = cbuf[i];
                AltBn128::FrElement *arr = (rc.m == 0) ? a.data() : b.data();
                E.fr.mul(aux, wtns[rc.s], rc.coef);
                E.fr.add(arr[rc.c], arr[rc.c], aux);
            }
        }
        advise_dontneed(zk.fd, sec4.offset, static_cast<size_t>(sec4.size));
        cbuf.clear(); cbuf.shrink_to_fit();

        pool.parallel_for(N, [&](uint64_t i0, uint64_t i1, uint32_t) {
            for (uint64_t i = i0; i < i1; ++i) {
                E.fr.mul(c[i], a[i], b[i]);
            }
        });

        ntt.coset_eval(a.data(), N, pool);
        ntt.coset_eval(b.data(), N, pool);
        ntt.coset_eval(c.data(), N, pool);

        pool.parallel_for(N, [&](uint64_t i0, uint64_t i1, uint32_t) {
            for (uint64_t i = i0; i < i1; ++i) {
                E.fr.mul(a[i], a[i], b[i]);
                E.fr.sub(a[i], a[i], c[i]);
                E.fr.fromMontgomery(a[i], a[i]);
            }
        });

        b.clear(); b.shrink_to_fit();
        c.clear(); c.shrink_to_fit();
        trim_heap();

        streaming_msm(E.g1, pih, zk.fd, sec9.offset, N, reinterpret_cast<const uint8_t *>(a.data()), forcedWindow, pool);
        a.clear(); a.shrink_to_fit();
        trim_heap();
    } else {
        // -------------------------------------------------------------------
        // 1-Buffer Out-Of-Core Spill Mode (domainSize >= 2^17)
        // Peak heap on legacy 2^19 (223.56 MiB zkey): ~27.5 MiB -> VmPeak < 48 MiB!
        // -------------------------------------------------------------------
        std::vector<AltBn128::FrElement> buf(N);
        constexpr uint64_t COEF_CHUNK = 16384; // ~704 KiB
        std::vector<RawCoef> cbuf(COEF_CHUNK);

        auto scan_sec4_matrix = [&](uint32_t target_m) {
            pool.parallel_for(N, [&](uint64_t i0, uint64_t i1, uint32_t) {
                for (uint64_t i = i0; i < i1; ++i) {
                    E.fr.copy(buf[i], E.fr.zero());
                }
            });
            advise_seq(zk.fd, sec4.offset, static_cast<size_t>(sec4.size));
            for (uint64_t base = 0; base < zk.nCoefs; base += COEF_CHUNK) {
                uint64_t cnt = std::min<uint64_t>(COEF_CHUNK, zk.nCoefs - base);
                pread_exact(
                    zk.fd,
                    cbuf.data(),
                    static_cast<size_t>(cnt) * sizeof(RawCoef),
                    sec4.offset + 4 + static_cast<off_t>(base * sizeof(RawCoef))
                );
                AltBn128::FrElement aux;
                for (uint64_t i = 0; i < cnt; ++i) {
                    const RawCoef &rc = cbuf[i];
                    if (rc.m != target_m) continue;
                    E.fr.mul(aux, wtns[rc.s], rc.coef);
                    E.fr.add(buf[rc.c], buf[rc.c], aux);
                }
            }
            advise_dontneed(zk.fd, sec4.offset, static_cast<size_t>(sec4.size));
        };

        int fdA = open_unlinked_temp();
        int fdB = open_unlinked_temp();
        int fdC = open_unlinked_temp();

        // Pass 1A: compute A -> spill to fdA
        scan_sec4_matrix(0);
        pwrite_exact(fdA, buf.data(), static_cast<size_t>(N) * 32ULL, 0);

        // Pass 1B: compute B in buf
        scan_sec4_matrix(1);
        cbuf.clear(); cbuf.shrink_to_fit();

        // Compute C = A * B in 1 MiB streaming chunks -> spill to fdC
        constexpr uint64_t IO_ELEMS = 32768; // 1 MiB
        {
            std::vector<AltBn128::FrElement> io(IO_ELEMS);
            for (uint64_t base = 0; base < N; base += IO_ELEMS) {
                uint64_t cnt = std::min<uint64_t>(IO_ELEMS, N - base);
                pread_exact(fdA, io.data(), static_cast<size_t>(cnt) * 32ULL, static_cast<off_t>(base * 32ULL));
                for (uint64_t i = 0; i < cnt; ++i) {
                    E.fr.mul(io[i], io[i], buf[base + i]);
                }
                pwrite_exact(fdC, io.data(), static_cast<size_t>(cnt) * 32ULL, static_cast<off_t>(base * 32ULL));
            }
        }

        // Release witness (-10.5 MiB) before NTT & PointsH MSM!
        wtns.clear(); wtns.shrink_to_fit();
        trim_heap();

        // Coset NTT on B (already in buf!) -> spill to fdB
        ntt.coset_eval(buf.data(), N, pool);
        pwrite_exact(fdB, buf.data(), static_cast<size_t>(N) * 32ULL, 0);

        // Coset NTT on A -> multiply by shifted B -> overwrite fdA
        pread_exact(fdA, buf.data(), static_cast<size_t>(N) * 32ULL, 0);
        ntt.coset_eval(buf.data(), N, pool);
        {
            std::vector<AltBn128::FrElement> io(IO_ELEMS);
            for (uint64_t base = 0; base < N; base += IO_ELEMS) {
                uint64_t cnt = std::min<uint64_t>(IO_ELEMS, N - base);
                pread_exact(fdB, io.data(), static_cast<size_t>(cnt) * 32ULL, static_cast<off_t>(base * 32ULL));
                for (uint64_t i = 0; i < cnt; ++i) {
                    E.fr.mul(buf[base + i], buf[base + i], io[i]);
                }
            }
        }
        close(fdB);
        pwrite_exact(fdA, buf.data(), static_cast<size_t>(N) * 32ULL, 0);

        // Coset NTT on C -> H = fromMontgomery(AB - C) in buf!
        pread_exact(fdC, buf.data(), static_cast<size_t>(N) * 32ULL, 0);
        close(fdC);
        ntt.coset_eval(buf.data(), N, pool);
        {
            std::vector<AltBn128::FrElement> io(IO_ELEMS);
            for (uint64_t base = 0; base < N; base += IO_ELEMS) {
                uint64_t cnt = std::min<uint64_t>(IO_ELEMS, N - base);
                pread_exact(fdA, io.data(), static_cast<size_t>(cnt) * 32ULL, static_cast<off_t>(base * 32ULL));
                for (uint64_t i = 0; i < cnt; ++i) {
                    E.fr.sub(buf[base + i], io[i], buf[base + i]);
                    E.fr.fromMontgomery(buf[base + i], buf[base + i]);
                }
            }
        }
        close(fdA);

        // MSM for PointsH (Section 9) while H is in buf
        streaming_msm(E.g1, pih, zk.fd, sec9.offset, N, reinterpret_cast<const uint8_t *>(buf.data()), forcedWindow, pool);

        // Free buf (-16 MiB) and reload witness for Sections 5..8!
        buf.clear(); buf.shrink_to_fit();
        trim_heap();
        load_witness(wtns);
    }

    auto t_msm0 = Clock::now();

    // Streaming MSMs for A (Sec 5), B1 (Sec 6), B2 (Sec 7), C (Sec 8)
    const uint8_t *wptr = reinterpret_cast<const uint8_t *>(wtns.data());
    streaming_msm(E.g1, pi_a, zk.fd, sec5.offset, zk.nVars, wptr, forcedWindow, pool);
    streaming_msm(E.g1, pib1, zk.fd, sec6.offset, zk.nVars, wptr, forcedWindow, pool);
    streaming_msm(E.g2, pi_b, zk.fd, sec7.offset, zk.nVars, wptr, forcedWindow, pool);
    uint64_t nC = (zk.nVars > zk.nPublic + 1) ? (zk.nVars - zk.nPublic - 1) : 0;
    streaming_msm(E.g1, pi_c, zk.fd, sec8.offset, nC, wptr + static_cast<size_t>(zk.nPublic + 1) * 32ULL, forcedWindow, pool);

    // Random blinding factors r, s (31 bytes -> strictly < r_BN254)
    AltBn128::FrElement r, s, rs;
    E.fr.copy(r, E.fr.zero());
    E.fr.copy(s, E.fr.zero());
    fill_random_bytes(&r.v[0], sizeof(r) - 1);
    fill_random_bytes(&s.v[0], sizeof(s) - 1);

    AltBn128::G1Point p1;
    AltBn128::G2Point p2;

    E.g1.add(pi_a, pi_a, zk.vk_alpha1);
    E.g1.mulByScalar(p1, zk.vk_delta1, reinterpret_cast<uint8_t *>(&r), sizeof(r));
    E.g1.add(pi_a, pi_a, p1);

    E.g2.add(pi_b, pi_b, zk.vk_beta2);
    E.g2.mulByScalar(p2, zk.vk_delta2, reinterpret_cast<uint8_t *>(&s), sizeof(s));
    E.g2.add(pi_b, pi_b, p2);

    E.g1.add(pib1, pib1, zk.vk_beta1);
    E.g1.mulByScalar(p1, zk.vk_delta1, reinterpret_cast<uint8_t *>(&s), sizeof(s));
    E.g1.add(pib1, pib1, p1);

    E.g1.add(pi_c, pi_c, pih);

    E.g1.mulByScalar(p1, pi_a, reinterpret_cast<uint8_t *>(&s), sizeof(s));
    E.g1.add(pi_c, pi_c, p1);

    E.g1.mulByScalar(p1, pib1, reinterpret_cast<uint8_t *>(&r), sizeof(r));
    E.g1.add(pi_c, pi_c, p1);

    E.fr.mul(rs, r, s);
    E.fr.toMontgomery(rs, rs);
    E.g1.mulByScalar(p1, zk.vk_delta1, reinterpret_cast<uint8_t *>(&rs), sizeof(rs));
    E.g1.sub(pi_c, pi_c, p1);

    // Projective -> Affine normalization
    AltBn128::G1PointAffine affA, affC;
    AltBn128::G2PointAffine affB;
    E.g1.copy(affA, pi_a);
    E.g2.copy(affB, pi_b);
    E.g1.copy(affC, pi_c);

    // Serialize snarkjs-compatible proof.json
    std::ostringstream pf;
    pf << "{"
       << "\"pi_a\":[\"" << E.f1.toString(affA.x) << "\",\"" << E.f1.toString(affA.y) << "\",\"1\"],"
       << "\"pi_b\":[[\"" << E.f1.toString(affB.x.a) << "\",\"" << E.f1.toString(affB.x.b) << "\"],"
       << "[\"" << E.f1.toString(affB.y.a) << "\",\"" << E.f1.toString(affB.y.b) << "\"],[\"1\",\"0\"]],"
       << "\"pi_c\":[\"" << E.f1.toString(affC.x) << "\",\"" << E.f1.toString(affC.y) << "\",\"1\"],"
       << "\"protocol\":\"groth16\",\"curve\":\"bn128\"}";

    {
        std::ofstream outP(proofPath);
        if (!outP) throw std::runtime_error("Cannot write proof file: " + proofPath);
        outP << pf.str();
    }
    {
        std::ofstream outPub(publicPath);
        if (!outPub) throw std::runtime_error("Cannot write public file: " + publicPath);
        outPub << publicJson;
    }

    if (printStats) {
        auto t_end = Clock::now();
        double total_ms = std::chrono::duration<double, std::milli>(t_end - t0).count();
        double qap_ntt_h_ms = std::chrono::duration<double, std::milli>(t_msm0 - t_qap0).count();
        double ab1b2c_msm_ms = std::chrono::duration<double, std::milli>(t_end - t_msm0).count();
        MemStats ms = read_mem_stats();
        std::fprintf(
            stderr,
            "STREAM_STATS mode=%s threads=%u nVars=%u domain=%llu total_ms=%.2f qap_ntt_h_ms=%.2f msm_ms=%.2f vm_peak_kb=%llu max_rss_kb=%llu\n",
            useSpill ? "spill_1buf" : "inram",
            nThreads,
            zk.nVars,
            static_cast<unsigned long long>(N),
            total_ms,
            qap_ntt_h_ms,
            ab1b2c_msm_ms,
            static_cast<unsigned long long>(ms.vm_peak_kb),
            static_cast<unsigned long long>(ms.max_rss_kb)
        );
    }
}

} // namespace

int main(int argc, char **argv) {
    uint32_t nThreads = 0;
    uint32_t forcedWindow = 0;
    bool forceSpill = false;
    bool printStats = false;
    std::vector<std::string> pos;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--threads" && i + 1 < argc) {
            nThreads = static_cast<uint32_t>(std::stoul(argv[++i]));
        } else if (a == "--window" && i + 1 < argc) {
            forcedWindow = static_cast<uint32_t>(std::stoul(argv[++i]));
        } else if (a == "--spill") {
            forceSpill = true;
        } else if (a == "--stats") {
            printStats = true;
        } else {
            pos.push_back(a);
        }
    }

    if (pos.size() != 4) {
        std::cerr << "Usage: streaming_prover [--threads N] [--window C] [--spill] [--stats] "
                     "<circuit.zkey> <witness.wtns> <proof.json> <public.json>\n";
        return EXIT_FAILURE;
    }

    if (nThreads == 0) {
        const char *env_t = std::getenv("STREAM_PROVER_THREADS");
        if (!env_t) env_t = std::getenv("OMP_NUM_THREADS");
        if (env_t && *env_t) {
            int v = std::atoi(env_t);
            if (v > 0) nThreads = static_cast<uint32_t>(v);
        }
    }
    if (nThreads == 0) {
#ifdef __APPLE__
        nThreads = 4;
#else
        nThreads = 2;
#endif
    }

    try {
        run_streaming_prove(pos[0], pos[1], pos[2], pos[3], nThreads, forcedWindow, forceSpill, printStats);
        return EXIT_SUCCESS;
    } catch (const std::exception &e) {
        std::cerr << "Error: " << e.what() << "\n";
        return EXIT_FAILURE;
    }
}
