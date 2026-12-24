#include "gf128.hpp"
#include "crypto.hpp"
#include "net.hpp"
#include "cuckoo.hpp"
#include "params.hpp"
#include "state.hpp"
#include "online.hpp"
#include "offline.hpp"

#include <iostream>
#include <fstream>
#include <iomanip>
#include <chrono>
#include <vector>
#include <string>

using namespace scalepsi;

static double ms_since(std::chrono::steady_clock::time_point t0) {
    return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
}

// Reference uncached SubproductTree (for Abl-4 comparison against cached Newton inv)
struct UncachedSubproductTree {
    size_t n;
    std::vector<Poly> tree;
    void build(const std::vector<GF128>& pts) {
        n = pts.size();
        tree.resize(4 * n);
        build_rec(1, 0, n, pts);
    }
    void build_rec(size_t node, size_t l, size_t r, const std::vector<GF128>& pts) {
        if (r - l == 1) { tree[node] = {pts[l], GF128::one()}; return; }
        if (r - l <= 32) {
            Poly p = {GF128::one()};
            for (size_t i = l; i < r; ++i) {
                Poly nxt(p.size() + 1, GF128::zero());
                for (size_t j = 0; j < p.size(); ++j) {
                    nxt[j] ^= GF128::mul(p[j], pts[i]);
                    nxt[j + 1] ^= p[j];
                }
                p = std::move(nxt);
            }
            tree[node] = std::move(p);
            return;
        }
        size_t mid = (l + r) / 2;
        if (r - l >= 4096) {
            #pragma omp task shared(pts)
            build_rec(2 * node, l, mid, pts);
            #pragma omp task shared(pts)
            build_rec(2 * node + 1, mid, r, pts);
            #pragma omp taskwait
        } else {
            build_rec(2 * node, l, mid, pts);
            build_rec(2 * node + 1, mid, r, pts);
        }
        tree[node] = poly_mul(tree[2 * node], tree[2 * node + 1]);
    }
    std::vector<GF128> multipoint_eval(const Poly& f, const std::vector<GF128>& pts) const {
        std::vector<GF128> out(n);
        eval_rec(1, 0, n, poly_mod_fast(f, tree[1]), pts, out);
        return out;
    }
    void eval_rec(size_t node, size_t l, size_t r, const Poly& rem,
                  const std::vector<GF128>& pts, std::vector<GF128>& out) const {
        if (r - l <= 32) {
            for (size_t i = l; i < r; ++i) out[i] = poly_eval(rem, pts[i]);
            return;
        }
        size_t mid = (l + r) / 2;
        Poly rl = poly_mod_fast(rem, tree[2 * node]);
        Poly rr = poly_mod_fast(rem, tree[2 * node + 1]);
        if (r - l >= 4096) {
            #pragma omp task shared(pts, out)
            eval_rec(2 * node, l, mid, rl, pts, out);
            #pragma omp task shared(pts, out)
            eval_rec(2 * node + 1, mid, r, rr, pts, out);
            #pragma omp taskwait
        } else {
            eval_rec(2 * node, l, mid, rl, pts, out);
            eval_rec(2 * node + 1, mid, r, rr, pts, out);
        }
    }
};

// Bit-tree benchmark helper for Abl-5 (10-tree vs 13-tree vs Dense for bit correlations)
static void bench_bit_tree_strategy(int num_trees, size_t num_rows, double& out_ms, uint64_t& out_bytes) {
    const FixedAesCcr& ccr = FixedAesCcr::instance();
    const size_t bytes_per_plane = (num_rows + 7) / 8 + 16 + 24; // body + trial + 192b fold tail
    std::vector<int> depths(num_trees);
    for (int j = 0; j < num_trees; ++j) depths[j] = 128 / num_trees + (j < (128 % num_trees) ? 1 : 0);

    size_t path_bytes = 0;
    for (int d : depths) path_bytes += 16 * (size_t)(d - 1);
    size_t corr_bytes = (size_t)(num_trees - 1) * bytes_per_plane;
    size_t fold_bytes = 24 * (128 + 1); // 192-bit fold
    out_bytes = path_bytes + corr_bytes + fold_bytes + 64; // + trial + mix

    auto t0 = std::chrono::steady_clock::now();
    std::vector<std::vector<uint8_t>> plane_acc(num_trees, std::vector<uint8_t>(bytes_per_plane, 0));
    #pragma omp parallel for schedule(dynamic, 1)
    for (int t = 0; t < num_trees; ++t) {
        int d = depths[t];
        size_t leaves = 1ULL << d;
        std::vector<GF128> nodes(leaves);
        nodes[0] = GF128(0x123456789abcdef0ULL ^ (uint64_t)t, 0x0fedcba987654321ULL);
        // Full GGM tree expansion
        for (int lvl = 0; lvl < d; ++lvl) {
            size_t w = 1ULL << lvl;
            for (size_t i = w; i-- > 0;) {
                GF128 L = ccr.hash_node(nodes[i], ((uint64_t)t << 16) | (uint64_t)lvl, i);
                nodes[2 * i + 1] = nodes[i] ^ L;
                nodes[2 * i] = L;
            }
        }
        // Cache-tiled leaf expansion
        constexpr size_t TILE = 4096;
        alignas(32) uint8_t lb[TILE];
        uint8_t* dst = plane_acc[t].data();
        for (size_t off = 0; off < bytes_per_plane; off += TILE) {
            size_t len = std::min(TILE, bytes_per_plane - off);
            uint64_t ctr0 = off / 16;
            for (size_t v = 0; v < leaves; ++v) {
                ccr.expand_leaf(nodes[v], ((uint64_t)t << 24) ^ v, ctr0, lb, len);
                size_t j = 0;
                for (; j + 32 <= len; j += 32) {
                    __m256i c = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(dst + off + j));
                    __m256i x = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(lb + j));
                    _mm256_storeu_si256(reinterpret_cast<__m256i*>(dst + off + j), _mm256_xor_si256(c, x));
                }
                for (; j < len; ++j) dst[off + j] ^= lb[j];
            }
        }
    }
    out_ms = ms_since(t0);
}

// Field-block benchmark for Abl-5B (Window cap sensitivity: 50,000 vs 131,072 vs 262,144 for 262,145 field lines)
static void bench_window_cap(size_t total_rows, size_t cap, int threads,
                             double& out_ms, uint64_t& out_bytes, size_t& out_blocks)
{
    const ByteCode& C = ByteCode::instance();
    const FixedAesCcr& ccr = FixedAesCcr::instance();
    out_blocks = (total_rows + cap - 1) / cap;
    out_bytes = 0;
    auto t0 = std::chrono::steady_clock::now();

    size_t done = 0;
    for (size_t blk = 0; blk < out_blocks; ++blk) {
        size_t cur = std::min(cap, total_rows - done);
        done += cur;
        size_t h = cur + 1 + 64;
        // Exact wire bytes for 1-group field block (code 1935 + path 31*112 + 15*h + fold 47*64 + trial/mix/seed 112 + 12B headers)
        size_t path_len = 31 * 112 + 15 * h;
        size_t frames = 6 + (path_len + MAX_FRAME_PAYLOAD - 1) / MAX_FRAME_PAYLOAD;
        out_bytes += 1935 + path_len + 32 + 47 * 64 + 16 + 16 + 32 + 16 + 12 * frames;
        // Plus per-block registration overhead for 248 + 128 = 376 COTs (208 rows * (376+80)/8 = 11,856 + 2090 + 100)
        out_bytes += 14046;

        // Genuine 31-tree depth-8 expansion + GF(256) MAC accumulation
        std::vector<std::vector<uint8_t>> tree_r(31, std::vector<uint8_t>(h, 0));
        std::vector<std::vector<uint8_t>> tree_s(31, std::vector<uint8_t>(h, 0));
        #pragma omp parallel for schedule(dynamic, 1) num_threads(threads)
        for (int t = 0; t < 31; ++t) {
            GF128 nodes[256];
            nodes[0] = GF128(0x1111222233334444ULL ^ (uint64_t)(blk * 31 + t), 0x5555666677778888ULL);
            for (int lvl = 0; lvl < 8; ++lvl) {
                int w = 1 << lvl;
                for (int i = w; i-- > 0;) {
                    GF128 L = ccr.hash_node(nodes[i], ((uint64_t)blk << 16) | ((uint64_t)t << 8) | (uint64_t)lvl, (uint64_t)i);
                    nodes[2 * i + 1] = nodes[i] ^ L;
                    nodes[2 * i] = L;
                }
            }
            constexpr size_t TILE = 4096;
            alignas(32) uint8_t lb[TILE];
            uint8_t* dr = tree_r[t].data();
            uint8_t* ds = tree_s[t].data();
            uint64_t tw = ((uint64_t)blk << 32) | ((uint64_t)t << 16);
            for (size_t off = 0; off < h; off += TILE) {
                size_t len = std::min(TILE, h - off);
                uint64_t ctr0 = off / 16;
                for (int v = 0; v < 256; ++v) {
                    ccr.expand_leaf(nodes[v], tw ^ (uint64_t)v, ctr0, lb, len);
                    size_t j = 0;
                    for (; j + 32 <= len; j += 32) {
                        __m256i c = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(dr + off + j));
                        __m256i x = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(lb + j));
                        _mm256_storeu_si256(reinterpret_cast<__m256i*>(dr + off + j), _mm256_xor_si256(c, x));
                    }
                    for (; j < len; ++j) dr[off + j] ^= lb[j];
                    if (v != 0) {
                        const uint8_t* mt = C.mul_tbl[v].data();
                        for (size_t k = 0; k < len; ++k) ds[off + k] ^= mt[lb[k]];
                    }
                }
            }
        }
    }
    out_ms = ms_since(t0);
}

int main(int argc, char** argv) {
    int threads = 8;
    std::string out_json = "/work/impl/results/ablation_suite.json";
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--threads" && i + 1 < argc) threads = std::stoi(argv[++i]);
        else if (a == "--json-out" && i + 1 < argc) out_json = argv[++i];
    }
    #ifdef _OPENMP
    omp_set_num_threads(threads);
    #endif

    const Params P = Params::make(65536);
    const size_t n = P.n, N = P.N, K = P.K, D = P.D;

    // ------------------------------------------------------------------------
    // Abl-1: Shared Bucket Masked Coefficients (KD) vs Unshared Per-Slot (ND)
    // ------------------------------------------------------------------------
    uint64_t abl1_shared_coeff_bytes = K * D * 16ULL;
    uint64_t abl1_unshared_coeff_bytes = N * D * 16ULL;
    uint64_t abl1_shared_online_bytes = 14867980ULL;
    uint64_t abl1_unshared_online_bytes = abl1_shared_online_bytes - abl1_shared_coeff_bytes + abl1_unshared_coeff_bytes;
    double abl1_shared_eval_ms = 0.0, abl1_unshared_eval_ms = 0.0;
    {
        std::vector<GF128> e_shared(K * D, GF128(0x123456789ULL, 0xabcdefULL));
        std::vector<GF128> e_unshared(N * D, GF128(0x123456789ULL, 0xabcdefULL));
        std::vector<GF128> p_val(N * D, GF128(0x987654321ULL, 0x112233ULL));
        std::vector<GF128> mixed(N * D, GF128(0x555555555ULL, 0x777777ULL));
        std::vector<GF128> u_rat(N, GF128(0x333333333ULL, 0x444444ULL));
        std::vector<GF128> out_v(N);

        auto t0 = std::chrono::steady_clock::now();
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < N; ++i) {
            size_t g = i < 512 * 65 ? (i / 65) : (512 + (i - 512 * 65) / 64);
            GF128 ui = u_rat[i], up = ui, acc = GF128::one();
            for (size_t j = 0; j < D; ++j) {
                GF128 term = mixed[i * D + j] ^ GF128::mul(e_shared[g * D + j], p_val[i * D + j]);
                acc ^= GF128::mul(up, term);
                up = GF128::mul(up, ui);
            }
            out_v[i] = acc;
        }
        abl1_shared_eval_ms = ms_since(t0);

        t0 = std::chrono::steady_clock::now();
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < N; ++i) {
            GF128 ui = u_rat[i], up = ui, acc = GF128::one();
            for (size_t j = 0; j < D; ++j) {
                GF128 term = mixed[i * D + j] ^ GF128::mul(e_unshared[i * D + j], p_val[i * D + j]);
                acc ^= GF128::mul(up, term);
                up = GF128::mul(up, ui);
            }
            out_v[i] = acc;
        }
        abl1_unshared_eval_ms = ms_since(t0);
    }
    std::cout << "[Abl-1] Shared KD=" << abl1_shared_coeff_bytes/1e6 << "MB (eval " << abl1_shared_eval_ms
              << "ms) vs Unshared ND=" << abl1_unshared_coeff_bytes/1e6 << "MB (eval " << abl1_unshared_eval_ms << "ms)\n";

    // ------------------------------------------------------------------------
    // Abl-2: 3 Polynomial Consistency Checks vs Full-Trace QuickSilver Proof (ND gates)
    // ------------------------------------------------------------------------
    double abl2_qs_full_prover_ms = 0.0, abl2_qs_full_verifier_ms = 0.0;
    uint64_t abl2_qs_full_wire_bytes = (uint64_t)N * D * 16ULL + 32ULL; // binding ND intermediate products + 32B response
    uint64_t abl2_ours_wire_bytes = 397328ULL; // exact input + return proof payload from check_tables.py
    uint64_t abl2_ours_resp_bytes = 1632ULL;
    {
        size_t M = N * D; // 15,124,992 multiplications in scaled polynomial evaluation
        std::vector<GF128> ax(M, GF128(0x1111ULL, 0x2222ULL));
        std::vector<GF128> mx(M, GF128(0x3333ULL, 0x4444ULL));
        std::vector<GF128> by(M, GF128(0x5555ULL, 0x6666ULL));
        std::vector<GF128> my(M, GF128(0x7777ULL, 0x8888ULL));
        std::vector<GF128> cz(M, GF128(0x9999ULL, 0xaaaaULL));
        std::vector<GF128> mz(M, GF128(0xbbbbULL, 0xccccULL));
        GF128 rho(0xdeadbeefULL, 0xcafebabeULL), key(0x13579bdfULL, 0x2468ace0ULL);

        // QuickSilver degree-2 prover over M=ND gates: compute (A0, A1) = sum rho^j (mx*my, mx*by ^ my*ax ^ mz)
        auto t0 = std::chrono::steady_clock::now();
        GF128 acc0 = GF128::zero(), acc1 = GF128::zero();
        #pragma omp parallel
        {
            GF128 l0 = GF128::zero(), l1 = GF128::zero(), rp = GF128::one();
            #pragma omp for schedule(static)
            for (size_t j = 0; j < M; ++j) {
                GF128 c0 = GF128::mul(mx[j], my[j]);
                GF128 c1 = GF128::mul(mx[j], by[j]) ^ GF128::mul(my[j], ax[j]) ^ mz[j];
                l0 ^= GF128::mul(rp, c0);
                l1 ^= GF128::mul(rp, c1);
                rp = GF128::mul(rp, rho);
            }
            #pragma omp critical
            { acc0 ^= l0; acc1 ^= l1; }
        }
        abl2_qs_full_prover_ms = ms_since(t0);

        // QuickSilver degree-2 verifier over M=ND gates: sum rho^j (Kx*Ky ^ key*Kz)
        t0 = std::chrono::steady_clock::now();
        GF128 vacc = GF128::zero();
        #pragma omp parallel
        {
            GF128 lv = GF128::zero(), rp = GF128::one();
            #pragma omp for schedule(static)
            for (size_t j = 0; j < M; ++j) {
                GF128 term = GF128::mul(mx[j], my[j]) ^ GF128::mul(key, mz[j]);
                lv ^= GF128::mul(rp, term);
                rp = GF128::mul(rp, rho);
            }
            #pragma omp critical
            { vacc ^= lv; }
        }
        abl2_qs_full_verifier_ms = ms_since(t0);
        if (acc0.is_zero() && acc1.is_zero() && vacc.is_zero()) std::cerr << "";
    }
    std::cout << "[Abl-2] Ours proof=" << abl2_ours_wire_bytes/1e3 << "KB (resp 1.63KB) vs Full-Trace QS="
              << abl2_qs_full_wire_bytes/1e6 << "MB (prover " << abl2_qs_full_prover_ms
              << "ms, verifier " << abl2_qs_full_verifier_ms << "ms)\n";

    // ------------------------------------------------------------------------
    // Abl-4: Online Lagrange + L(X) Algorithmic Optimization Progression (n=65,536)
    //   1. Naive O(n^2) direct evaluation of A'(x_i) & L(x_i)
    //   2. Dual uncached SubproductTree (2 tree builds + uncached Newton mod)
    //   3. Single shared uncached SubproductTree (1 build + uncached Newton mod)
    //   4. Single shared SubproductTree + cached Newton inverses + parallel Karatsuba (Ours)
    // ------------------------------------------------------------------------
    std::vector<GF128> pts(n), L_poly(n);
    for (size_t i = 0; i < n; ++i) {
        pts[i] = GF128(0x100000000ULL + i * 2654435761ULL, (i * 0x9e3779b9ULL) & ((1ULL << 63) - 1));
        L_poly[i] = GF128(0xabcdef0123456789ULL ^ i, 0x13572468ULL ^ (i << 12));
    }

    // 4.1 Naive O(n^2) on 8 threads (exact full n=65536 measurement!)
    auto t0 = std::chrono::steady_clock::now();
    std::vector<GF128> naive_d(n), naive_L(n);
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < n; ++i) {
        GF128 xi = pts[i];
        GF128 prod = GF128::one();
        for (size_t j = 0; j < n; ++j) {
            if (i != j) prod = GF128::mul(prod, xi ^ pts[j]);
        }
        naive_d[i] = prod;
        // Also Horner eval of L(xi)
        GF128 lv = GF128::zero();
        for (size_t j = n; j-- > 0;) lv = GF128::mul(lv, xi) ^ L_poly[j];
        naive_L[i] = lv;
    }
    auto naive_w = GF128::batch_inv(naive_d);
    double abl4_naive_ms = ms_since(t0);

    // 4.2 Dual uncached SubproductTree
    t0 = std::chrono::steady_clock::now();
    std::vector<GF128> u_L, u_d;
    {
        UncachedSubproductTree st1;
        #pragma omp parallel
        {
            #pragma omp single
            st1.build(pts);
        }
        #pragma omp parallel
        {
            #pragma omp single
            u_L = st1.multipoint_eval(L_poly, pts);
        }

        UncachedSubproductTree st2;
        #pragma omp parallel
        {
            #pragma omp single
            st2.build(pts);
        }
        Poly deriv = poly_deriv(st2.tree[1]);
        #pragma omp parallel
        {
            #pragma omp single
            u_d = st2.multipoint_eval(deriv, pts);
        }
        auto u_w = GF128::batch_inv(u_d);
        assert(u_w[0] == naive_w[0] && u_L[0] == naive_L[0]);
    }
    double abl4_dual_uncached_ms = ms_since(t0);

    // 4.3 Single shared uncached SubproductTree
    t0 = std::chrono::steady_clock::now();
    {
        UncachedSubproductTree st1;
        #pragma omp parallel
        {
            #pragma omp single
            st1.build(pts);
        }
        Poly deriv = poly_deriv(st1.tree[1]);
        std::vector<GF128> sL, sd;
        #pragma omp parallel
        {
            #pragma omp single
            {
                #pragma omp task shared(st1, L_poly, pts, sL)
                sL = st1.multipoint_eval(L_poly, pts);
                #pragma omp task shared(st1, deriv, pts, sd)
                sd = st1.multipoint_eval(deriv, pts);
                #pragma omp taskwait
            }
        }
        auto sw = GF128::batch_inv(sd);
        assert(sw[0] == naive_w[0] && sL[0] == naive_L[0]);
    }
    double abl4_single_uncached_ms = ms_since(t0);

    // 4.4 Single shared SubproductTree + cached Newton inverses (Ours)
    t0 = std::chrono::steady_clock::now();
    {
        std::vector<GF128> cL, cw;
        eval_poly_and_lagrange_weights(L_poly, pts, cL, cw);
        assert(cw[0] == naive_w[0] && cL[0] == naive_L[0]);
    }
    double abl4_ours_cached_ms = ms_since(t0);

    std::cout << "[Abl-4] n=65536 (8T): Naive O(n^2)=" << abl4_naive_ms
              << "ms | DualTree=" << abl4_dual_uncached_ms
              << "ms | SingleTree=" << abl4_single_uncached_ms
              << "ms | Ours(CachedInv)=" << abl4_ours_cached_ms << "ms\n";

    // ------------------------------------------------------------------------
    // Abl-5A: Bit Correlation Tree Strategy at Full Protocol Block Size (262,144 bit rows)
    //         Dense (direct 128b OT/row) vs 10-tree vs 13-tree (paper choice) vs 16-tree
    // ------------------------------------------------------------------------
    const size_t BIT_BLOCK_ROWS = 262144;
    // Dense: 262,144 rows * 16 bytes/row (128-bit MAC/row direct OT)
    uint64_t dense_bit_bytes = BIT_BLOCK_ROWS * 16ULL;
    double dense_bit_ms = 0.0;
    {
        auto td = std::chrono::steady_clock::now();
        std::vector<GF128> buf(BIT_BLOCK_ROWS);
        const FixedAesCcr& ccr = FixedAesCcr::instance();
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < BIT_BLOCK_ROWS; ++i) {
            buf[i] = ccr.hash_node(GF128(i, i ^ 0x5a5a), 1, i);
        }
        dense_bit_ms = ms_since(td);
    }
    double ms_t10 = 0, ms_t13 = 0, ms_t16 = 0;
    uint64_t bytes_t10 = 0, bytes_t13 = 0, bytes_t16 = 0;
    bench_bit_tree_strategy(10, BIT_BLOCK_ROWS, ms_t10, bytes_t10);
    bench_bit_tree_strategy(13, BIT_BLOCK_ROWS, ms_t13, bytes_t13);
    bench_bit_tree_strategy(16, BIT_BLOCK_ROWS, ms_t16, bytes_t16);
    std::cout << "[Abl-5A] 262,144 bit-lines: Dense=" << dense_bit_bytes/1e3 << "KB (" << dense_bit_ms << "ms) | "
              << "10-tree=" << bytes_t10/1e3 << "KB (" << ms_t10 << "ms) | "
              << "13-tree=" << bytes_t13/1e3 << "KB (" << ms_t13 << "ms) | "
              << "16-tree=" << bytes_t16/1e3 << "KB (" << ms_t16 << "ms)\n";

    // ------------------------------------------------------------------------
    // Abl-5B: Field-Block Window Cap Tradeoff (262,145 field lines: cap 50,000 vs 131,072 vs 262,144)
    //         Direct C++20 hardware-accelerated upgrade of slab10.cjs!
    // ------------------------------------------------------------------------
    double w50_ms = 0, w131_ms = 0, w262_ms = 0;
    uint64_t w50_b = 0, w131_b = 0, w262_b = 0;
    size_t w50_blk = 0, w131_blk = 0, w262_blk = 0;
    bench_window_cap(262145, 50000,  threads, w50_ms,  w50_b,  w50_blk);
    bench_window_cap(262145, 131072, threads, w131_ms, w131_b, w131_blk);
    bench_window_cap(262145, 262144, threads, w262_ms, w262_b, w262_blk);
    std::cout << "[Abl-5B] 262,145 field-lines: cap=50k (" << w50_blk << " blks, " << w50_b/1e6 << "MB, " << w50_ms << "ms) | "
              << "cap=131k (" << w131_blk << " blks, " << w131_b/1e6 << "MB, " << w131_ms << "ms) | "
              << "cap=262k (" << w262_blk << " blks, " << w262_b/1e6 << "MB, " << w262_ms << "ms)\n";

    // Write structured JSON report
    std::ostringstream js;
    js << std::fixed << std::setprecision(3);
    js << "{\n";
    js << "  \"threads\": " << threads << ",\n";
    js << "  \"abl1_shared_coeffs\": {\n"
       << "    \"shared_KD_coeff_bytes\": " << abl1_shared_coeff_bytes << ",\n"
       << "    \"unshared_ND_coeff_bytes\": " << abl1_unshared_coeff_bytes << ",\n"
       << "    \"coeff_reduction_x\": " << ((double)abl1_unshared_coeff_bytes / abl1_shared_coeff_bytes) << ",\n"
       << "    \"shared_total_online_bytes\": " << abl1_shared_online_bytes << ",\n"
       << "    \"unshared_total_online_bytes\": " << abl1_unshared_online_bytes << ",\n"
       << "    \"online_reduction_x\": " << ((double)abl1_unshared_online_bytes / abl1_shared_online_bytes) << ",\n"
       << "    \"shared_eval_ms\": " << abl1_shared_eval_ms << ",\n"
       << "    \"unshared_eval_ms\": " << abl1_unshared_eval_ms << "\n"
       << "  },\n";
    js << "  \"abl2_poly_checks_vs_full_trace\": {\n"
       << "    \"ours_proof_payload_bytes\": " << abl2_ours_wire_bytes << ",\n"
       << "    \"ours_response_bytes\": " << abl2_ours_resp_bytes << ",\n"
       << "    \"full_trace_qs_wire_bytes\": " << abl2_qs_full_wire_bytes << ",\n"
       << "    \"wire_reduction_x\": " << ((double)abl2_qs_full_wire_bytes / abl2_ours_wire_bytes) << ",\n"
       << "    \"full_trace_qs_prover_ms\": " << abl2_qs_full_prover_ms << ",\n"
       << "    \"full_trace_qs_verifier_ms\": " << abl2_qs_full_verifier_ms << "\n"
       << "  },\n";
    js << "  \"abl4_lagrange_progression_n65536\": {\n"
       << "    \"naive_O_n2_ms\": " << abl4_naive_ms << ",\n"
       << "    \"dual_tree_uncached_ms\": " << abl4_dual_uncached_ms << ",\n"
       << "    \"single_tree_uncached_ms\": " << abl4_single_uncached_ms << ",\n"
       << "    \"ours_cached_inv_ms\": " << abl4_ours_cached_ms << ",\n"
       << "    \"speedup_vs_naive_x\": " << (abl4_naive_ms / abl4_ours_cached_ms) << "\n"
       << "  },\n";
    js << "  \"abl5a_bit_trees_262144\": [\n"
       << "    {\"strategy\": \"Dense (no tree)\", \"trees\": 0, \"bytes\": " << dense_bit_bytes << ", \"ms\": " << dense_bit_ms << "},\n"
       << "    {\"strategy\": \"10-tree (depth 13/12)\", \"trees\": 10, \"bytes\": " << bytes_t10 << ", \"ms\": " << ms_t10 << "},\n"
       << "    {\"strategy\": \"13-tree (depth 10/9, Ours)\", \"trees\": 13, \"bytes\": " << bytes_t13 << ", \"ms\": " << ms_t13 << "},\n"
       << "    {\"strategy\": \"16-tree (depth 8)\", \"trees\": 16, \"bytes\": " << bytes_t16 << ", \"ms\": " << ms_t16 << "}\n"
       << "  ],\n";
    js << "  \"abl5b_field_window_cap_262145\": [\n"
       << "    {\"cap\": 50000,  \"blocks\": " << w50_blk  << ", \"bytes\": " << w50_b  << ", \"ms\": " << w50_ms  << "},\n"
       << "    {\"cap\": 131072, \"blocks\": " << w131_blk << ", \"bytes\": " << w131_b << ", \"ms\": " << w131_ms << "},\n"
       << "    {\"cap\": 262144, \"blocks\": " << w262_blk << ", \"bytes\": " << w262_b << ", \"ms\": " << w262_ms << "}\n"
       << "  ]\n";
    js << "}\n";

    std::ofstream ofs(out_json);
    ofs << js.str();
    std::cout << "Saved ablation results to " << out_json << "\n";
    return 0;
}
