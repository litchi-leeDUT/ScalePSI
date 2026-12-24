#pragma once
#include <cstdint>
#include <cmath>
#include <stdexcept>
#include <string>

namespace scalepsi {

struct Params {
    size_t n;       // keys per party (power of 2, e.g., 65536)
    size_t K;       // number of buckets (power of 2, e.g., 1024; K/2 left, K/2 right)
    size_t N;       // padded data slots (multiple of 32, > n, e.g., 66048)
    size_t D;       // max bucket polynomial degree (e.g., 229)
    int bkt_bits;   // log2(K/2) (e.g., 9 for K=1024)
    int tau_bits;   // ceil(log2(N)) (e.g., 17 for N=66048)
    size_t W;       // Benes wires = 2*n (power of 2, >= N)

    // Canonical profile from paper Table 1 (n=65536, K=1024, N=66048, D=229)
    static Params make(size_t n_keys, size_t K_opt = 0, size_t D_opt = 0) {
        Params p{};
        p.n = n_keys;
        if (n_keys == 65536 && K_opt == 0 && D_opt == 0) {
            p.K = 1024;
            p.N = 66048;
            p.D = 229;
        } else {
            // Sensible scaling: average ~64 keys per bucket (so K = n/64, min 16)
            if (K_opt > 0) {
                p.K = K_opt;
            } else {
                p.K = std::max<size_t>(16, n_keys / 64);
                // ensure power of 2
                size_t k2 = 16;
                while (k2 < p.K) k2 <<= 1;
                p.K = k2;
            }
            // Match paper's ~0.78% padding (64.5 slots/bucket), rounded to multiple of 32
            size_t slots_per_bkt_lo = n_keys / p.K;
            p.N = p.K * slots_per_bkt_lo + p.K / 2;
            if (p.N <= n_keys) p.N = n_keys + p.K / 2;
            p.N = ((p.N + 31) / 32) * 32;

            if (D_opt > 0) {
                p.D = D_opt;
            } else {
                // Compute D so that K * Pr[Bin(n, 2/K) >= D+1] < 2^{-40}
                double mu = 2.0 * (double)n_keys / (double)p.K;
                // Chernoff/normal estimate + exact binomial tail search
                size_t d = (size_t)std::ceil(mu);
                while (d < n_keys) {
                    // Log-probability via Stirling/Chernoff upper bound:
                    // D_KL(q || p) where q = (d+1)/n, p_bin = 2/K
                    double q = (double)(d + 1) / (double)n_keys;
                    double pb = 2.0 / (double)p.K;
                    if (q < 1.0) {
                        double kl = q * std::log(q / pb) + (1.0 - q) * std::log((1.0 - q) / (1.0 - pb));
                        double log2_tail = std::log2((double)p.K) - (double)n_keys * kl / std::log(2.0);
                        if (log2_tail <= -41.5) break;
                    }
                    d++;
                }
                p.D = d;
            }
        }
        p.bkt_bits = 0;
        size_t halfK = p.K / 2;
        while ((1ULL << p.bkt_bits) < halfK) p.bkt_bits++;
        if ((1ULL << p.bkt_bits) != halfK)
            throw std::runtime_error("K must be a power of 2 >= 4");
        p.tau_bits = 0;
        while ((1ULL << p.tau_bits) < p.N) p.tau_bits++;
        p.W = 1;
        while (p.W < p.N) p.W <<= 1;
        if (p.W < 2 * p.n) p.W = 2 * p.n;
        return p;
    }

    size_t cap_hi() const { return (N + K - 1) / K; }
    size_t cap_lo() const { return N / K; }
    size_t num_hi() const { return N % K; }
    size_t bucket_cap(size_t g) const { return g < num_hi() ? cap_hi() : cap_lo(); }
    size_t KD() const { return K * D; }
    size_t ND() const { return N * D; }
    size_t retained_rows() const { return (N + K) * D; }
    size_t raw_rows() const { return (N + 2 * K) * D; }
};

} // namespace scalepsi
