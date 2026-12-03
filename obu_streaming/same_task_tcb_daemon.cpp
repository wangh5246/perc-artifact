// PERC v5 (2026-12-01): Same-Task ARM64 Process-Isolated Fare-Bounding Daemon
// HONEST SCOPE: ARM64 process-isolated software reference (modeling TrustZone/OP-TEE
// isolated TCB over AF_UNIX IPC; NO physical discrete I2C SE, TrustZone secure-world
// fuses, or onboard INA219 wattmeter present; /dev/i2c-20,21 on Pi 4 are HDMI DDC).
//
// Computes the EXACT SAME Bellman upper bound U* and incremental release Delta R on the
// EXACT SAME Rome (396-cell CSR + 9-layer suffix) AND Taiwan (65-gantry DAG CSR + 3-class
// suffix) inputs as PERC's Groth16 circuits, and signs compact typed release attestations
// with OpenSSL 3 ECDSA-P256 (X.509/DER) for apples-to-apples Same-Task comparison.

#include <algorithm>
#include <array>
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <openssl/evp.h>
#include <openssl/pem.h>
#include <openssl/sha.h>
#include <signal.h>
#include <stdexcept>
#include <string>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>
#include <vector>

#ifdef __APPLE__
#include <mach/mach.h>
#endif

namespace {

constexpr uint32_t OP_PING = 1;
constexpr uint32_t OP_ROME_T1 = 2;
constexpr uint32_t OP_ROME_T2 = 3;
constexpr uint32_t OP_TAIWAN_T1 = 4;
constexpr uint32_t OP_TAIWAN_T2 = 5;
constexpr uint32_t OP_SHUTDOWN = 6;

bool read_exact(int fd, void *buf, size_t n) {
    uint8_t *p = static_cast<uint8_t *>(buf);
    size_t got = 0;
    while (got < n) {
        ssize_t r = read(fd, p + got, n - got);
        if (r < 0) { if (errno == EINTR) continue; return false; }
        if (r == 0) return false;
        got += static_cast<size_t>(r);
    }
    return true;
}

bool write_exact(int fd, const void *buf, size_t n) {
    const uint8_t *p = static_cast<const uint8_t *>(buf);
    size_t sent = 0;
    while (sent < n) {
        ssize_t w = write(fd, p + sent, n - sent);
        if (w < 0) { if (errno == EINTR) continue; return false; }
        sent += static_cast<size_t>(w);
    }
    return true;
}

struct ProcMem {
    uint64_t vm_rss_kb = 0, vm_hwm_kb = 0, vm_data_kb = 0, vm_peak_kb = 0;
};

ProcMem get_proc_mem() {
    ProcMem m;
#ifdef __linux__
    std::ifstream in("/proc/self/status");
    std::string line;
    while (std::getline(in, line)) {
        if (line.rfind("VmRSS:", 0) == 0) std::sscanf(line.c_str() + 6, "%llu", reinterpret_cast<unsigned long long *>(&m.vm_rss_kb));
        else if (line.rfind("VmHWM:", 0) == 0) std::sscanf(line.c_str() + 6, "%llu", reinterpret_cast<unsigned long long *>(&m.vm_hwm_kb));
        else if (line.rfind("VmData:", 0) == 0) std::sscanf(line.c_str() + 7, "%llu", reinterpret_cast<unsigned long long *>(&m.vm_data_kb));
        else if (line.rfind("VmPeak:", 0) == 0) std::sscanf(line.c_str() + 7, "%llu", reinterpret_cast<unsigned long long *>(&m.vm_peak_kb));
    }
#elif defined(__APPLE__)
    mach_task_basic_info info;
    mach_msg_type_number_t count = MACH_TASK_BASIC_INFO_COUNT;
    if (task_info(mach_task_self(), MACH_TASK_BASIC_INFO, reinterpret_cast<task_info_t>(&info), &count) == KERN_SUCCESS) {
        m.vm_rss_kb = info.resident_size / 1024ULL;
        m.vm_hwm_kb = info.resident_size_max / 1024ULL;
        m.vm_peak_kb = info.virtual_size / 1024ULL;
    }
#endif
    return m;
}

struct RomeAssets {
    uint32_t n = 0, slots = 0, short_cap = 0, long_cap = 0;
    std::vector<uint8_t> sink;
    std::vector<uint32_t> csr_row_ptr, short_row_ptr;
    std::vector<uint16_t> csr_col_idx, short_col_idx;
    std::vector<uint16_t> rate_exact, rate_upper;
    std::vector<uint32_t> suffix_max;

    void load(const std::string &path) {
        std::ifstream f(path, std::ios::binary);
        if (!f) throw std::runtime_error("Cannot open Rome assets: " + path);
        char magic[4]; f.read(magic, 4);
        if (std::memcmp(magic, "PTCB", 4) != 0) throw std::runtime_error("Bad PTCB magic");
        uint32_t n_csr = 0, n_short = 0;
        f.read(reinterpret_cast<char *>(&n), 4);
        f.read(reinterpret_cast<char *>(&slots), 4);
        f.read(reinterpret_cast<char *>(&short_cap), 4);
        f.read(reinterpret_cast<char *>(&long_cap), 4);
        f.read(reinterpret_cast<char *>(&n_csr), 4);
        f.read(reinterpret_cast<char *>(&n_short), 4);
        sink.resize(n);
        csr_row_ptr.resize(n + 1); csr_col_idx.resize(n_csr);
        short_row_ptr.resize(n + 1); short_col_idx.resize(n_short);
        rate_exact.resize(static_cast<size_t>(slots) * n);
        rate_upper.resize(static_cast<size_t>(slots) * n);
        suffix_max.resize(static_cast<size_t>(slots + 1) * n);
        f.read(reinterpret_cast<char *>(sink.data()), n);
        f.read(reinterpret_cast<char *>(csr_row_ptr.data()), (n + 1) * sizeof(uint32_t));
        f.read(reinterpret_cast<char *>(csr_col_idx.data()), n_csr * sizeof(uint16_t));
        f.read(reinterpret_cast<char *>(short_row_ptr.data()), (n + 1) * sizeof(uint32_t));
        f.read(reinterpret_cast<char *>(short_col_idx.data()), n_short * sizeof(uint16_t));
        f.read(reinterpret_cast<char *>(rate_exact.data()), rate_exact.size() * sizeof(uint16_t));
        f.read(reinterpret_cast<char *>(rate_upper.data()), rate_upper.size() * sizeof(uint16_t));
        f.read(reinterpret_cast<char *>(suffix_max.data()), suffix_max.size() * sizeof(uint32_t));
        if (!f) throw std::runtime_error("Truncated Rome assets");
    }

    int64_t tier1_upper(uint32_t k, const uint16_t walk[9], const uint16_t meas[8]) const {
        int64_t accrued = 0;
        for (uint32_t i = 0; i < k && i < slots; ++i) {
            accrued += static_cast<int64_t>(meas[i]) * rate_exact[static_cast<size_t>(i) * n + walk[i]];
        }
        return accrued + static_cast<int64_t>(suffix_max[static_cast<size_t>(k) * n + walk[k]]);
    }

    int64_t tier2_frontier_upper(
        uint32_t slot_idx, uint32_t opened, uint32_t cur_u, uint32_t cur_v,
        uint32_t meas, uint32_t is_long, uint32_t cap, uint32_t fault,
        const int64_t *f_old, const uint8_t *live_old
    ) const {
        std::vector<int64_t> f_new(n, 0);
        std::vector<uint8_t> live_new(n, 0);
        if (opened) {
            live_new[cur_v] = 1;
            f_new[cur_v] = f_old[cur_u] + static_cast<int64_t>(meas) * rate_exact[static_cast<size_t>(slot_idx) * n + cur_u];
        } else {
            int64_t eff_cap = fault ? 0 : static_cast<int64_t>(cap);
            if (is_long) {
                int64_t best_ns = -1;
                for (uint32_t u = 0; u < n; ++u) {
                    if (live_old[u] && !sink[u]) {
                        int64_t c = f_old[u] + eff_cap * rate_upper[static_cast<size_t>(slot_idx) * n + u];
                        if (c > best_ns) best_ns = c;
                    }
                }
                for (uint32_t v = 0; v < n; ++v) {
                    int64_t best = -1;
                    if (sink[v] && live_old[v]) {
                        best = f_old[v] + eff_cap * rate_upper[static_cast<size_t>(slot_idx) * n + v];
                    }
                    if (best_ns >= 0 && best_ns > best) best = best_ns;
                    if (best >= 0) { live_new[v] = 1; f_new[v] = best; }
                }
            } else {
                for (uint32_t u = 0; u < n; ++u) {
                    if (!live_old[u]) continue;
                    int64_t cand = f_old[u] + eff_cap * rate_upper[static_cast<size_t>(slot_idx) * n + u];
                    for (uint32_t e = short_row_ptr[u]; e < short_row_ptr[u + 1]; ++e) {
                        uint32_t v = short_col_idx[e];
                        if (!live_new[v] || cand > f_new[v]) { live_new[v] = 1; f_new[v] = cand; }
                    }
                }
            }
        }
        int64_t u_star = 0;
        for (uint32_t v = 0; v < n; ++v) {
            if (live_new[v]) {
                int64_t tot = f_new[v] + static_cast<int64_t>(suffix_max[static_cast<size_t>(slot_idx + 1) * n + v]);
                if (tot > u_star) u_star = tot;
            }
        }
        return u_star;
    }
};

struct TaiwanAssets {
    uint32_t n = 0, slots = 0, n_classes = 0;
    std::vector<uint32_t> row_ptr;
    std::vector<uint16_t> col_idx, fares;
    std::vector<uint32_t> suffix_max; // [c][k][u]

    void load(const std::string &path) {
        std::ifstream f(path, std::ios::binary);
        if (!f) throw std::runtime_error("Cannot open Taiwan assets: " + path);
        char magic[4]; f.read(magic, 4);
        if (std::memcmp(magic, "TTCB", 4) != 0) throw std::runtime_error("Bad TTCB magic");
        uint32_t n_edges = 0;
        f.read(reinterpret_cast<char *>(&n), 4);
        f.read(reinterpret_cast<char *>(&slots), 4);
        f.read(reinterpret_cast<char *>(&n_classes), 4);
        f.read(reinterpret_cast<char *>(&n_edges), 4);
        row_ptr.resize(n + 1); col_idx.resize(n_edges);
        fares.resize(static_cast<size_t>(n_classes) * n);
        suffix_max.resize(static_cast<size_t>(n_classes) * (slots + 1) * n);
        f.read(reinterpret_cast<char *>(row_ptr.data()), (n + 1) * sizeof(uint32_t));
        f.read(reinterpret_cast<char *>(col_idx.data()), n_edges * sizeof(uint16_t));
        f.read(reinterpret_cast<char *>(fares.data()), fares.size() * sizeof(uint16_t));
        f.read(reinterpret_cast<char *>(suffix_max.data()), suffix_max.size() * sizeof(uint32_t));
        if (!f) throw std::runtime_error("Truncated Taiwan assets");
    }

    uint32_t suf(uint32_t c, uint32_t k, uint32_t u) const {
        return suffix_max[(static_cast<size_t>(c) * (slots + 1) + k) * n + u];
    }

    int64_t tier1_upper(uint32_t vc, uint32_t k, const uint16_t walk[9]) const {
        int64_t accrued = 0;
        for (uint32_t i = 0; i < k && i < slots; ++i) {
            accrued += fares[static_cast<size_t>(vc) * n + walk[i]];
        }
        return accrued + static_cast<int64_t>(suf(vc, k, walk[k]));
    }

    int64_t tier2_frontier_upper(
        uint32_t vc, uint32_t slot_idx, uint32_t opened, uint32_t cur_u, uint32_t cur_v,
        uint32_t excused, const int64_t *f_old, const uint8_t *live_old
    ) const {
        std::vector<int64_t> f_new(n, 0);
        std::vector<uint8_t> live_new(n, 0);
        if (opened) {
            live_new[cur_v] = 1;
            f_new[cur_v] = f_old[cur_u] + fares[static_cast<size_t>(vc) * n + cur_u];
        } else {
            for (uint32_t u = 0; u < n; ++u) {
                if (!live_old[u]) continue;
                int64_t step_fare = excused ? 0 : static_cast<int64_t>(fares[static_cast<size_t>(vc) * n + u]);
                int64_t cand = f_old[u] + step_fare;
                for (uint32_t e = row_ptr[u]; e < row_ptr[u + 1]; ++e) {
                    uint32_t v = col_idx[e];
                    if (!live_new[v] || cand > f_new[v]) { live_new[v] = 1; f_new[v] = cand; }
                }
            }
        }
        int64_t u_star = 0;
        for (uint32_t v = 0; v < n; ++v) {
            if (live_new[v]) {
                int64_t tot = f_new[v] + static_cast<int64_t>(suf(vc, slot_idx + 1, v));
                if (tot > u_star) u_star = tot;
            }
        }
        return u_star;
    }
};

struct AttestationMsg {
    uint32_t region;     // 0=rome, 1=taiwan
    uint32_t tier;       // 1 or 2
    uint64_t sid_low64;
    uint32_t revision;
    uint32_t deposit;
    uint64_t u_star;
    uint64_t delta_r;
    uint64_t old_refund;
};

std::vector<uint8_t> sign_p256(EVP_PKEY *key, const void *msg, size_t msg_len) {
    EVP_MD_CTX *mctx = EVP_MD_CTX_new();
    size_t sig_len = 0;
    if (EVP_DigestSignInit(mctx, nullptr, EVP_sha256(), nullptr, key) != 1 ||
        EVP_DigestSign(mctx, nullptr, &sig_len, static_cast<const uint8_t *>(msg), msg_len) != 1) {
        EVP_MD_CTX_free(mctx);
        throw std::runtime_error("P256 sign size failed");
    }
    std::vector<uint8_t> sig(sig_len);
    if (EVP_DigestSign(mctx, sig.data(), &sig_len, static_cast<const uint8_t *>(msg), msg_len) != 1) {
        EVP_MD_CTX_free(mctx);
        throw std::runtime_error("P256 sign failed");
    }
    sig.resize(sig_len);
    EVP_MD_CTX_free(mctx);
    return sig;
}

EVP_PKEY *load_priv_pem(const std::string &path) {
    FILE *fp = std::fopen(path.c_str(), "rb");
    if (!fp) throw std::runtime_error("Cannot open key: " + path);
    EVP_PKEY *k = PEM_read_PrivateKey(fp, nullptr, nullptr, nullptr);
    std::fclose(fp);
    if (!k) throw std::runtime_error("PEM_read_PrivateKey failed");
    return k;
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 5) {
        std::cerr << "Usage: " << argv[0] << " <sock_path> <rome_assets.bin> <taiwan_assets.bin> <p256_priv.pem>\n";
        return 2;
    }
    signal(SIGPIPE, SIG_IGN);
    const std::string sock_path = argv[1];
    RomeAssets rome; rome.load(argv[2]);
    TaiwanAssets tw; tw.load(argv[3]);
    EVP_PKEY *p256_key = load_priv_pem(argv[4]);

    ::unlink(sock_path.c_str());
    int srv = ::socket(AF_UNIX, SOCK_STREAM, 0);
    if (srv < 0) { std::perror("socket"); return 1; }
    sockaddr_un addr{};
    addr.sun_family = AF_UNIX;
    std::strncpy(addr.sun_path, sock_path.c_str(), sizeof(addr.sun_path) - 1);
    if (::bind(srv, reinterpret_cast<sockaddr *>(&addr), sizeof(addr)) != 0 || ::listen(srv, 4) != 0) {
        std::perror("bind/listen"); ::close(srv); return 1;
    }

    bool running = true;
    while (running) {
        int cfd = ::accept(srv, nullptr, nullptr);
        if (cfd < 0) continue;
        while (running) {
            uint32_t op = 0;
            if (!read_exact(cfd, &op, 4)) break;
            if (op == OP_SHUTDOWN) {
                uint32_t ok = 1;
                write_exact(cfd, &ok, 4);
                running = false;
                break;
            } else if (op == OP_PING) {
                ProcMem pm = get_proc_mem();
                uint64_t out[6] = {
                    pm.vm_rss_kb, pm.vm_hwm_kb, pm.vm_data_kb, pm.vm_peak_kb,
                    static_cast<uint64_t>(rome.csr_row_ptr.size() * 4 + rome.csr_col_idx.size() * 2),
                    static_cast<uint64_t>(tw.row_ptr.size() * 4 + tw.col_idx.size() * 2),
                };
                write_exact(cfd, out, sizeof(out));
            } else if (op == OP_ROME_T1) {
                uint64_t hdr[5]; // sid, rev, deposit, old_upper, old_refund
                uint32_t k = 0;
                uint16_t walk[9], meas[8];
                if (!read_exact(cfd, hdr, sizeof(hdr)) || !read_exact(cfd, &k, 4) ||
                    !read_exact(cfd, walk, sizeof(walk)) || !read_exact(cfd, meas, sizeof(meas))) break;
                int64_t u_star = rome.tier1_upper(k, walk, meas);
                int64_t eff_u = std::min<int64_t>(static_cast<int64_t>(hdr[3]), u_star);
                int64_t dr = std::max<int64_t>(0, static_cast<int64_t>(hdr[2]) - eff_u - static_cast<int64_t>(hdr[4]));
                AttestationMsg att{0, 1, hdr[0], static_cast<uint32_t>(hdr[1]), static_cast<uint32_t>(hdr[2]),
                                   static_cast<uint64_t>(u_star), static_cast<uint64_t>(dr), hdr[4]};
                auto sig = sign_p256(p256_key, &att, sizeof(att));
                uint32_t slen = static_cast<uint32_t>(sig.size());
                write_exact(cfd, &att, sizeof(att));
                write_exact(cfd, &slen, 4);
                write_exact(cfd, sig.data(), slen);
            } else if (op == OP_ROME_T2) {
                uint64_t hdr[5]; // sid, rev, deposit, old_upper, old_refund
                uint32_t p8[8];  // slot_idx, opened, cur_u, cur_v, meas, is_long, cap, fault
                int64_t f_old[396];
                uint8_t live_old[396];
                if (!read_exact(cfd, hdr, sizeof(hdr)) || !read_exact(cfd, p8, sizeof(p8)) ||
                    !read_exact(cfd, f_old, sizeof(f_old)) || !read_exact(cfd, live_old, sizeof(live_old))) break;
                int64_t u_star = rome.tier2_frontier_upper(p8[0], p8[1], p8[2], p8[3], p8[4], p8[5], p8[6], p8[7], f_old, live_old);
                int64_t eff_u = std::min<int64_t>(static_cast<int64_t>(hdr[3]), u_star);
                int64_t dr = std::max<int64_t>(0, static_cast<int64_t>(hdr[2]) - eff_u - static_cast<int64_t>(hdr[4]));
                AttestationMsg att{0, 2, hdr[0], static_cast<uint32_t>(hdr[1]), static_cast<uint32_t>(hdr[2]),
                                   static_cast<uint64_t>(u_star), static_cast<uint64_t>(dr), hdr[4]};
                auto sig = sign_p256(p256_key, &att, sizeof(att));
                uint32_t slen = static_cast<uint32_t>(sig.size());
                write_exact(cfd, &att, sizeof(att));
                write_exact(cfd, &slen, 4);
                write_exact(cfd, sig.data(), slen);
            } else if (op == OP_TAIWAN_T1) {
                uint64_t hdr[5];
                uint32_t p2[2]; // vc, k
                uint16_t walk[9];
                if (!read_exact(cfd, hdr, sizeof(hdr)) || !read_exact(cfd, p2, sizeof(p2)) ||
                    !read_exact(cfd, walk, sizeof(walk))) break;
                int64_t u_star = tw.tier1_upper(p2[0], p2[1], walk);
                int64_t eff_u = std::min<int64_t>(static_cast<int64_t>(hdr[3]), u_star);
                int64_t dr = std::max<int64_t>(0, static_cast<int64_t>(hdr[2]) - eff_u - static_cast<int64_t>(hdr[4]));
                AttestationMsg att{1, 1, hdr[0], static_cast<uint32_t>(hdr[1]), static_cast<uint32_t>(hdr[2]),
                                   static_cast<uint64_t>(u_star), static_cast<uint64_t>(dr), hdr[4]};
                auto sig = sign_p256(p256_key, &att, sizeof(att));
                uint32_t slen = static_cast<uint32_t>(sig.size());
                write_exact(cfd, &att, sizeof(att));
                write_exact(cfd, &slen, 4);
                write_exact(cfd, sig.data(), slen);
            } else if (op == OP_TAIWAN_T2) {
                uint64_t hdr[5];
                uint32_t p6[6]; // vc, slot_idx, opened, cur_u, cur_v, excused
                int64_t f_old[65];
                uint8_t live_old[65];
                if (!read_exact(cfd, hdr, sizeof(hdr)) || !read_exact(cfd, p6, sizeof(p6)) ||
                    !read_exact(cfd, f_old, sizeof(f_old)) || !read_exact(cfd, live_old, sizeof(live_old))) break;
                int64_t u_star = tw.tier2_frontier_upper(p6[0], p6[1], p6[2], p6[3], p6[4], p6[5], f_old, live_old);
                int64_t eff_u = std::min<int64_t>(static_cast<int64_t>(hdr[3]), u_star);
                int64_t dr = std::max<int64_t>(0, static_cast<int64_t>(hdr[2]) - eff_u - static_cast<int64_t>(hdr[4]));
                AttestationMsg att{1, 2, hdr[0], static_cast<uint32_t>(hdr[1]), static_cast<uint32_t>(hdr[2]),
                                   static_cast<uint64_t>(u_star), static_cast<uint64_t>(dr), hdr[4]};
                auto sig = sign_p256(p256_key, &att, sizeof(att));
                uint32_t slen = static_cast<uint32_t>(sig.size());
                write_exact(cfd, &att, sizeof(att));
                write_exact(cfd, &slen, 4);
                write_exact(cfd, sig.data(), slen);
            } else {
                break;
            }
        }
        ::close(cfd);
    }

    ::close(srv);
    ::unlink(sock_path.c_str());
    EVP_PKEY_free(p256_key);
    return 0;
}
