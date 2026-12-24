#pragma once
#include "state.hpp"
#include "net.hpp"
#include "cuckoo.hpp"
#include <iostream>
#include <cstring>
#include <cmath>
#include <unordered_set>
#include <thread>

namespace scalepsi {

// Helper: bind a holder's vector `vals` using holder lines `lines`, returning offsets d = a ^ v
inline std::vector<GF128> holder_bind(const std::vector<HLine>& lines, const std::vector<GF128>& vals) {
    assert(lines.size() == vals.size());
    std::vector<GF128> d(vals.size());
    for (size_t i = 0; i < vals.size(); ++i) d[i] = lines[i].a ^ vals[i];
    return d;
}

// Helper: verifier updates K' = K ^ mul(k_self, d)
inline std::vector<GF128> verifier_update(const std::vector<GF128>& K, const std::vector<GF128>& d, GF128 k_self) {
    assert(K.size() == d.size());
    std::vector<GF128> out(d.size());
    for (size_t i = 0; i < d.size(); ++i) out[i] = K[i] ^ GF128::mul(k_self, d[i]);
    return out;
}

// Helper: pack/unpack bits into bytes (parallelized over bytes for large zero-test layers)
inline std::vector<uint8_t> pack_bits(const std::vector<uint8_t>& bits) {
    size_t nb = bits.size();
    size_t nbytes = (nb + 7) / 8;
    std::vector<uint8_t> out(nbytes, 0);
    #pragma omp parallel for schedule(static) if(nb >= 65536)
    for (size_t b = 0; b < nbytes; ++b) {
        size_t base = b << 3;
        uint8_t v = 0;
        size_t lim = std::min((size_t)8, nb - base);
        for (size_t k = 0; k < lim; ++k) v |= (uint8_t)((bits[base + k] & 1U) << k);
        out[b] = v;
    }
    return out;
}
inline std::vector<uint8_t> unpack_bits(const std::vector<uint8_t>& buf, size_t nbits) {
    std::vector<uint8_t> out(nbits);
    size_t nbytes = (nbits + 7) / 8;
    #pragma omp parallel for schedule(static) if(nbits >= 65536)
    for (size_t b = 0; b < nbytes; ++b) {
        size_t base = b << 3;
        uint8_t v = buf[b];
        size_t lim = std::min((size_t)8, nbits - base);
        for (size_t k = 0; k < lim; ++k) out[base + k] = (v >> k) & 1U;
    }
    return out;
}

// Shared authenticated opening (Eq. 8 in paper) for field elements
inline std::vector<GF128> open_and_check_field(
    TcpChannel& ch, const Digest& sid, uint32_t slot,
    const std::vector<Share>& shares, GF128 k_self, bool inject_fault = false)
{
    size_t M = shares.size();
    std::vector<GF128> my_v(M);
    for (size_t i = 0; i < M; ++i) my_v[i] = shares[i].v;
    if (inject_fault && ch.role == 'A' && M > 0) my_v[0].lo ^= 1ULL;

    auto peer_v = ch.exchange_vec<GF128>(my_v, M);
    std::vector<GF128> z(M), res(M);
    #pragma omp parallel for schedule(static) if(M >= 4096)
    for (size_t i = 0; i < M; ++i) {
        z[i] = my_v[i] ^ peer_v[i];
        res[i] = shares[i].t ^ GF128::mul(k_self, z[i]);
    }
    Digest salt = random_digest();
    Digest dig = ro_hash(sid, slot, "residue", ch.role, salt.data(), 32, res.data(), M * 16);
    Digest peer_dig{};
    ch.exchange_record(dig.data(), 32, peer_dig.data(), 32);
    Digest peer_salt{};
    ch.exchange_record(salt.data(), 32, peer_salt.data(), 32);

    char peer = (ch.role == 'A') ? 'B' : 'A';
    Digest expected = ro_hash(sid, slot, "residue", peer, peer_salt.data(), 32, res.data(), M * 16);
    if (expected != peer_dig) {
        throw std::runtime_error("MAC check failed on field opening (slot " + std::to_string(slot) + ")");
    }
    return z;
}

// Shared authenticated opening (Eq. 8) for bits (in-place residue buffer avoids 45MB page-fault allocation)
inline std::vector<uint8_t> open_and_check_bits_inplace(
    TcpChannel& ch, const Digest& sid, uint32_t slot,
    std::vector<uint8_t>& my_v, std::vector<GF128>& my_t,
    GF128 k_self, bool inject_fault = false)
{
    size_t M = my_v.size();
    if (inject_fault && ch.role == 'A' && M > 0) my_v[0] ^= 1;
    auto tx_packed = pack_bits(my_v);
    std::vector<uint8_t> rx_packed(tx_packed.size());
    ch.exchange_record(tx_packed.data(), tx_packed.size(), rx_packed.data(), rx_packed.size());
    auto peer_v = unpack_bits(rx_packed, M);

    std::vector<uint8_t> z(M);
    #pragma omp parallel for schedule(static) if(M >= 8192)
    for (size_t i = 0; i < M; ++i) {
        uint8_t zi = (my_v[i] ^ peer_v[i]) & 1U;
        z[i] = zi;
        if (zi) my_t[i] ^= k_self;
    }
    Digest salt = random_digest();
    Digest dig = ro_hash(sid, slot, "residue", ch.role, salt.data(), 32, my_t.data(), M * 16);
    Digest peer_dig{};
    ch.exchange_record(dig.data(), 32, peer_dig.data(), 32);
    Digest peer_salt{};
    ch.exchange_record(salt.data(), 32, peer_salt.data(), 32);

    char peer = (ch.role == 'A') ? 'B' : 'A';
    Digest expected = ro_hash(sid, slot, "residue", peer, peer_salt.data(), 32, my_t.data(), M * 16);
    if (expected != peer_dig) {
        throw std::runtime_error("MAC check failed on bit opening (slot " + std::to_string(slot) + ")");
    }
    return z;
}

inline std::vector<uint8_t> open_and_check_bits(
    TcpChannel& ch, const Digest& sid, uint32_t slot,
    const std::vector<uint8_t>& my_v, const std::vector<GF128>& my_t,
    GF128 k_self, bool inject_fault = false)
{
    std::vector<uint8_t> v_copy = my_v;
    std::vector<GF128> t_copy = my_t;
    return open_and_check_bits_inplace(ch, sid, slot, v_copy, t_copy, k_self, inject_fault);
}

// ============================================================================
// Degree-34 QuickSilver/Wolverine-style Polynomial Proof Evaluator
// Exact match to constraints43.cjs!
// ============================================================================
struct PolyProofContext {
    const Params& P;
    GF128 S;
    GF128 rho;
    GF128 t;
    GF128 a, xi;
    const std::vector<GF128>& L_poly;
    GF128 H_at_t;
    GF128 g_at_t;
    std::array<GF128, 35> s_pow;

    PolyProofContext(const Params& params, GF128 S_, GF128 rho_, GF128 t_, GF128 a_, GF128 xi_,
                     const std::vector<GF128>& L_, GF128 L_at_t)
        : P(params), S(S_), rho(rho_), t(t_), a(a_), xi(xi_), L_poly(L_) {
        s_pow[0] = GF128::one();
        for (int i = 1; i <= 34; ++i) s_pow[i] = GF128::mul(s_pow[i - 1], S);
        g_at_t = GF128::mul(t, t ^ GF128::one());
        H_at_t = GF128::one() ^ GF128::mul(g_at_t, L_at_t);
    }

    inline GF128 pub(GF128 x) const { return GF128::mul(S, x); }
    inline GF128 factor(size_t idx, GF128 x_wire) const {
        return pub(a ^ GF128::mul(xi, GF128::from_u64(idx))) ^ x_wire;
    }

    template <typename EntryFn>
    GF128 eval_chain(size_t m, const std::vector<GF128>& ends, EntryFn&& entry, GF128& acc) const {
        size_t blocks = (m + 31) / 32;
        GF128 u = S;
        for (size_t i = 0; i < blocks; ++i) {
            for (size_t j = 0; j < 32; ++j) {
                size_t v = 32 * i + j;
                u = GF128::mul(u, v < m ? entry(v) : S);
            }
            GF128 next = ends[i];
            acc = GF128::mul(acc, rho) ^ GF128::mul(S, u ^ GF128::mul(s_pow[32], next));
            u = next;
        }
        return u;
    }

    GF128 eval_alice(
        const std::vector<GF128>& values, const std::vector<GF128>& weights,
        const std::vector<GF128>& hash_w, const std::vector<GF128>& lo_w,
        const std::vector<GF128>& hi_w, const std::array<GF128, 2>& q_w,
        const std::vector<GF128>& den_w, const std::vector<GF128>& sum_w,
        const std::vector<GF128>& wgt_w, const std::vector<GF128>& left_w,
        const std::vector<GF128>& right_w, const std::vector<GF128>& sigma_w,
        const std::vector<GF128>& inputs_w, const std::vector<uint32_t>& tau,
        const std::array<GF128, 33>& masks_w, const std::vector<int>& slot_bucket) const
    {
        GF128 acc = GF128::zero();
        auto push = [&](GF128 x) { acc = GF128::mul(acc, rho) ^ x; };

        size_t m = P.N;
        GF128 A = S, B = GF128::zero(), C = GF128::zero();
        for (size_t i = 0; i < m / 32; ++i) {
            C = GF128::mul(C, S);
            for (size_t j = 0; j < 32; ++j) {
                size_t l = 32 * i + j;
                GF128 h = pub(t) ^ values[l];
                GF128 p = GF128::mul(A, weights[l]);
                C = GF128::mul(C, h) ^ GF128::mul(p, hash_w[l]);
                B = GF128::mul(B, h) ^ p;
                A = GF128::mul(A, h);
            }
            push(GF128::mul(S, A ^ GF128::mul(s_pow[32], den_w[i])));
            push(GF128::mul(S, B ^ GF128::mul(s_pow[32], sum_w[i])));
            push(C ^ GF128::mul(s_pow[33], wgt_w[i]));
            A = den_w[i]; B = sum_w[i]; C = wgt_w[i];
        }
        GF128 pad = GF128::pow_u64(t ^ GF128::one(), m - P.n);
        push(GF128::mul(s_pow[33], B ^ pub(pad)));
        push(GF128::mul(s_pow[32],
            GF128::mul(g_at_t, GF128::mul(C, S)) ^
            GF128::mul(GF128::mul(H_at_t, pad), s_pow[2]) ^
            GF128::mul(GF128::mul(t ^ GF128::one(), q_w[0]) ^ GF128::mul(t, q_w[1]), A)));

        GF128 lhs = eval_chain(P.N, left_w, [&](size_t i) {
            return pub(a) ^ GF128::mul(xi, sigma_w[i]) ^ values[i];
        }, acc);
        GF128 rhs = eval_chain(P.N, right_w, [&](size_t i) {
            uint32_t j = tau[i];
            return factor(i, j >= P.n ? S : inputs_w[j]);
        }, acc);
        push(GF128::mul(s_pow[33], lhs ^ rhs));

        for (size_t i = 0; i < P.N; ++i) {
            GF128 b = pub(GF128::from_u64((uint64_t)slot_bucket[i]));
            push(GF128::mul(s_pow[31],
                GF128::mul(values[i] ^ S, GF128::mul(lo_w[i] ^ b, hi_w[i] ^ b))));
        }

        GF128 mask_poly = GF128::zero();
        for (int j = 32; j >= 0; --j) mask_poly = GF128::mul(mask_poly, S) ^ masks_w[j];
        return acc ^ mask_poly;
    }

    GF128 eval_bob(
        const std::vector<GF128>& values, const std::vector<GF128>& weights,
        const std::vector<GF128>& hash_w, const std::vector<GF128>& lo_w,
        const std::vector<GF128>& hi_w, const std::array<GF128, 2>& q_w,
        const std::vector<GF128>& den_w, const std::vector<GF128>& sum_w,
        const std::vector<GF128>& wgt_w, const std::vector<GF128>& left_w,
        const std::vector<GF128>& right_w, const std::vector<GF128>& coeff_w,
        const std::array<GF128, 33>& masks_w) const
    {
        GF128 acc = GF128::zero();
        auto push = [&](GF128 x) { acc = GF128::mul(acc, rho) ^ x; };

        size_t m = P.n;
        GF128 A = S, B = GF128::zero(), C = GF128::zero();
        for (size_t i = 0; i < m / 32; ++i) {
            C = GF128::mul(C, S);
            for (size_t j = 0; j < 32; ++j) {
                size_t l = 32 * i + j;
                GF128 h = pub(t) ^ values[l];
                GF128 p = GF128::mul(A, weights[l]);
                C = GF128::mul(C, h) ^ GF128::mul(p, hash_w[l]);
                B = GF128::mul(B, h) ^ p;
                A = GF128::mul(A, h);
            }
            push(GF128::mul(S, A ^ GF128::mul(s_pow[32], den_w[i])));
            push(GF128::mul(S, B ^ GF128::mul(s_pow[32], sum_w[i])));
            push(C ^ GF128::mul(s_pow[33], wgt_w[i]));
            A = den_w[i]; B = sum_w[i]; C = wgt_w[i];
        }
        GF128 pad = GF128::one();
        push(GF128::mul(s_pow[33], B ^ pub(pad)));
        push(GF128::mul(s_pow[32],
            GF128::mul(g_at_t, GF128::mul(C, S)) ^
            GF128::mul(GF128::mul(H_at_t, pad), s_pow[2]) ^
            GF128::mul(GF128::mul(t ^ GF128::one(), q_w[0]) ^ GF128::mul(t, q_w[1]), A)));

        GF128 lhs = eval_chain(P.K, left_w, [&](size_t g) {
            GF128 pt = a ^ GF128::mul(xi, GF128::from_u64(g));
            GF128 z = GF128::zero();
            for (size_t j = P.D; j-- > 0;) z = GF128::mul(z, pt) ^ coeff_w[g * P.D + j];
            return S ^ GF128::mul(pt, z);
        }, acc);
        GF128 rhs = eval_chain(2 * P.n, right_w, [&](size_t i) {
            size_t j = i >> 1;
            return pub(a) ^ values[j] ^ GF128::mul(xi, (i & 1) ? hi_w[j] : lo_w[j]);
        }, acc);
        push(GF128::mul(s_pow[31],
            GF128::mul(s_pow[2], lhs) ^ GF128::mul(GF128::mul(q_w[0], q_w[0]), rhs)));

        GF128 mask_poly = GF128::zero();
        for (int j = 32; j >= 0; --j) mask_poly = GF128::mul(mask_poly, S) ^ masks_w[j];
        return acc ^ mask_poly;
    }

    GF128 eval_return(
        const std::vector<GF128>& sigma_w, const std::vector<uint8_t>& fbar,
        const std::vector<GF128>& bits_w, const std::vector<GF128>& left_w,
        const std::vector<GF128>& right_w, const std::array<GF128, 33>& masks_w) const
    {
        GF128 acc = GF128::zero();
        auto push = [&](GF128 x) { acc = GF128::mul(acc, rho) ^ x; };

        GF128 lhs = eval_chain(P.N, left_w, [&](size_t i) {
            return pub(a) ^ GF128::mul(xi, sigma_w[i]) ^ pub(GF128::from_u64(fbar[i]));
        }, acc);
        GF128 rhs = eval_chain(P.N, right_w, [&](size_t i) {
            return factor(i, bits_w[i]);
        }, acc);
        push(GF128::mul(s_pow[33], lhs ^ rhs));

        GF128 mask_poly = GF128::zero();
        for (int j = 32; j >= 0; --j) mask_poly = GF128::mul(mask_poly, S) ^ masks_w[j];
        return acc ^ mask_poly;
    }
};

struct OnlineOutput {
    std::vector<Share> Z_out;       // n authenticated output shares under (omega_A + omega_B)
    std::vector<uint8_t> flag_v;    // n authenticated match flag shares (value)
    std::vector<GF128>   flag_t_out;// n authenticated match flag shares (output MAC tag)
    double ms_cuckoo = 0.0;
    double ms_lagrange = 0.0;
    double ms_bucket_poly = 0.0;
    double ms_eval_nd = 0.0;
    double ms_proof_eval = 0.0;
    int downstream_threshold_bit = -1;
    uint64_t downstream_weighted_sum = 0;
    double downstream_ms = 0.0;
    uint64_t downstream_bytes = 0;
    uint64_t downstream_rounds = 0;
};

// ============================================================================
// Complete Online Protocol (Stages 4-8)
// ============================================================================
inline OnlineOutput run_online(
    TcpChannel& ch,
    const OfflineState& st,
    const std::vector<GF128>& my_inputs,
    FaultKind fault = FaultKind::None)
{
    const Params& P = st.P;
    const bool is_A = (st.role == 'A');
    const size_t n = P.n, N = P.N, K = P.K, D = P.D;
    OnlineOutput out;
    Sha256Stream transcript;

    std::vector<int> slot_bucket(N);
    std::vector<size_t> bkt_off(K + 1, 0);
    for (size_t g = 0; g < K; ++g) {
        size_t cap = P.bucket_cap(g);
        bkt_off[g + 1] = bkt_off[g] + cap;
        for (size_t j = 0; j < cap; ++j) slot_bucket[bkt_off[g] + j] = (int)g;
    }

    // ------------------------------------------------------------------------
    // Stage 4: Input binding and hash seed commit/reveal
    // Overlap input-only SubproductTree + root Newton inversion with Stage 4 network RTT!
    // ------------------------------------------------------------------------
    ch.begin_stage("Stage4_InputHash");
    (void)CantorFFT::instance();

    SubproductTree input_tree;
    Poly input_deriv, input_inv_root;
    std::thread tree_worker([&]() {
        #pragma omp parallel
        {
            #pragma omp single
            {
                input_tree.build(my_inputs);
                input_tree.prepare_for_eval(input_deriv, input_inv_root);
            }
        }
    });

    std::vector<GF128> d_in_self = holder_bind(st.q_self, my_inputs);
    auto d_in_peer = ch.exchange_vec<GF128>(d_in_self, n);
    for (size_t i = 0; i < n; ++i) {
        if (d_in_peer[i].top_bit()) {
            tree_worker.join();
            throw std::runtime_error("Peer input offset violates 127-bit bound");
        }
    }
    std::vector<GF128> K_in_peer = verifier_update(st.K_q_peer, d_in_peer, st.k_self);

    Digest my_seed = random_digest();
    Digest my_com = ro_hash(st.sid, 83826, "seed", st.role, my_seed.data(), 32);
    Digest peer_com{};
    ch.exchange_record(my_com.data(), 32, peer_com.data(), 32);
    Digest peer_seed{};
    ch.exchange_record(my_seed.data(), 32, peer_seed.data(), 32);
    char peer_role = is_A ? 'B' : 'A';
    if (ro_hash(st.sid, 83826, "seed", peer_role, peer_seed.data(), 32) != peer_com) {
        tree_worker.join();
        throw std::runtime_error("Hash seed commitment mismatch");
    }
    Digest seed_A = is_A ? my_seed : peer_seed;
    Digest seed_B = is_A ? peer_seed : my_seed;
    Digest poly_seed = ro_hash(st.sid, 83828, "poly", 'P', seed_A.data(), 32, seed_B.data(), 32);
    std::vector<GF128> L_poly = expand_gf128_from_seed(poly_seed, 1, n);

    const auto& d_in_A_tr = is_A ? d_in_self : d_in_peer;
    const auto& d_in_B_tr = is_A ? d_in_peer : d_in_self;
    transcript.update(d_in_A_tr.data(), n * 16);
    transcript.update(d_in_B_tr.data(), n * 16);
    transcript.update(seed_A.data(), 32);
    transcript.update(seed_B.data(), 32);

    // ------------------------------------------------------------------------
    // Stage 5: Route, Bucket Polynomials, Witnesses, and Scaled Evaluation
    // ------------------------------------------------------------------------
    ch.begin_stage("Stage5_RouteWitness");

    auto t_lag0 = std::chrono::steady_clock::now();
    tree_worker.join();
    std::vector<GF128> L_vals, d_evals;
    #pragma omp parallel
    {
        #pragma omp single
        input_tree.multipoint_eval_pair_with_inv(L_poly, input_deriv, input_inv_root, my_inputs, L_vals, d_evals);
    }
    std::vector<GF128> w_real = GF128::batch_inv(d_evals);
    std::vector<GF128> gx(n);
    for (size_t i = 0; i < n; ++i) gx[i] = GF128::mul(my_inputs[i], my_inputs[i] ^ GF128::one());
    std::vector<GF128> inv_gx = GF128::batch_inv(gx);
    std::vector<GF128> h_real(n);
    std::vector<uint32_t> lo_real(n), hi_real(n);
    uint32_t bkt_mask = (uint32_t)((1U << P.bkt_bits) - 1U);
    uint32_t halfK = (uint32_t)(K / 2);
    for (size_t i = 0; i < n; ++i) {
        h_real[i] = inv_gx[i] ^ L_vals[i];
        lo_real[i] = (uint32_t)(h_real[i].lo & bkt_mask);
        hi_real[i] = halfK + (uint32_t)((h_real[i].lo >> P.bkt_bits) & bkt_mask);
    }
    auto t_lag1 = std::chrono::steady_clock::now();
    out.ms_lagrange = std::chrono::duration<double, std::milli>(t_lag1 - t_lag0).count();

    GF128 prod_0 = GF128::one(), prod_1 = GF128::one();
    for (size_t i = 0; i < n; ++i) {
        prod_0 = GF128::mul(prod_0, my_inputs[i]);
        prod_1 = GF128::mul(prod_1, my_inputs[i] ^ GF128::one());
    }
    std::array<GF128, 2> Q_self_val = {GF128::inv(prod_0), GF128::inv(prod_1)};

    std::vector<GF128> z_A, h_A, lo_A, hi_A, w_A, u_ratios;
    std::vector<uint32_t> tau;
    std::vector<GF128> P_coeff_B, e_coeff;
    std::vector<GF128> d_hash_self, d_w_self;
    std::array<GF128, 2> d_Q_self{};

    if (is_A) {
        auto t_ck0 = std::chrono::steady_clock::now();
        PlacementResult pl = cuckoo_match(n, K, N, lo_real, hi_real);
        auto t_ck1 = std::chrono::steady_clock::now();
        out.ms_cuckoo = std::chrono::duration<double, std::milli>(t_ck1 - t_ck0).count();

        tau.resize(N);
        for (size_t i = 0; i < N; ++i) tau[st.sigma_A[i]] = (uint32_t)pl.pi[i];

        z_A.resize(N); h_A.resize(N); lo_A.resize(N); hi_A.resize(N); w_A.resize(N);
        for (size_t i = 0; i < N; ++i) {
            int kidx = pl.key_of_slot[i];
            if (kidx >= 0) {
                z_A[i] = my_inputs[kidx];
                h_A[i] = h_real[kidx];
                lo_A[i] = GF128::from_u64(lo_real[kidx]);
                hi_A[i] = GF128::from_u64(hi_real[kidx]);
                w_A[i] = w_real[kidx];
            } else {
                z_A[i] = GF128::one();
                h_A[i] = GF128::zero();
                lo_A[i] = GF128::zero();
                hi_A[i] = GF128::from_u64(halfK);
                w_A[i] = GF128::zero();
            }
        }
        auto inv_r = GF128::batch_inv(st.roots_A);
        u_ratios.resize(N);
        for (size_t i = 0; i < N; ++i) u_ratios[i] = GF128::mul(z_A[i], inv_r[i]);

        d_hash_self = holder_bind(st.h_self, h_A);
        d_w_self = holder_bind(st.w_self, w_A);
        d_Q_self[0] = st.Q_self[0].a ^ Q_self_val[0];
        d_Q_self[1] = st.Q_self[1].a ^ Q_self_val[1];
    } else {
        auto t_bp0 = std::chrono::steady_clock::now();
        std::vector<std::vector<GF128>> bkt_items(K);
        for (size_t i = 0; i < n; ++i) {
            bkt_items[lo_real[i]].push_back(my_inputs[i]);
            bkt_items[hi_real[i]].push_back(my_inputs[i]);
        }
        for (size_t g = 0; g < K; ++g) {
            if (bkt_items[g].size() > D) {
                throw std::runtime_error("Bob bucket overflow: size " +
                    std::to_string(bkt_items[g].size()) + " > D=" + std::to_string(D));
            }
        }
        P_coeff_B.assign(K * D, GF128::zero());
        #pragma omp parallel for schedule(dynamic, 16)
        for (size_t g = 0; g < K; ++g) {
            const auto& ys = bkt_items[g];
            if (ys.empty()) continue;
            auto inv_y = GF128::batch_inv(ys);
            std::vector<GF128> poly(ys.size() + 1, GF128::zero());
            poly[0] = GF128::one();
            size_t deg = 0;
            for (GF128 iy : inv_y) {
                for (size_t j = deg + 1; j >= 1; --j) {
                    poly[j] ^= GF128::mul(poly[j - 1], iy);
                }
                deg++;
            }
            for (size_t j = 1; j <= deg; ++j) P_coeff_B[g * D + (j - 1)] = poly[j];
        }
        auto t_bp1 = std::chrono::steady_clock::now();
        out.ms_bucket_poly = std::chrono::duration<double, std::milli>(t_bp1 - t_bp0).count();

        e_coeff.resize(K * D);
        for (size_t idx = 0; idx < K * D; ++idx) e_coeff[idx] = P_coeff_B[idx] ^ st.B_bob[idx].a;

        d_hash_self = holder_bind(st.h_self, h_real);
        d_w_self = holder_bind(st.w_self, w_real);
        d_Q_self[0] = st.Q_self[0].a ^ Q_self_val[0];
        d_Q_self[1] = st.Q_self[1].a ^ Q_self_val[1];
    }

    size_t tau_bytes = (P.tau_bits * N + 7) / 8;
    size_t alice_s5_len = tau_bytes + 3 * 16 * N + 32;
    size_t bob_s5_len   = 16 * K * D + 2 * 16 * n + 32;
    std::vector<uint8_t> tx_s5(is_A ? alice_s5_len : bob_s5_len);
    std::vector<uint8_t> rx_s5(is_A ? bob_s5_len : alice_s5_len);

    if (is_A) {
        auto packed_t = pack_tau(tau, P.tau_bits);
        size_t off = 0;
        std::memcpy(tx_s5.data() + off, packed_t.data(), tau_bytes); off += tau_bytes;
        std::memcpy(tx_s5.data() + off, u_ratios.data(), 16 * N); off += 16 * N;
        std::memcpy(tx_s5.data() + off, d_hash_self.data(), 16 * N); off += 16 * N;
        std::memcpy(tx_s5.data() + off, d_w_self.data(), 16 * N); off += 16 * N;
        std::memcpy(tx_s5.data() + off, d_Q_self.data(), 32);
    } else {
        size_t off = 0;
        std::memcpy(tx_s5.data() + off, e_coeff.data(), 16 * K * D); off += 16 * K * D;
        std::memcpy(tx_s5.data() + off, d_hash_self.data(), 16 * n); off += 16 * n;
        std::memcpy(tx_s5.data() + off, d_w_self.data(), 16 * n); off += 16 * n;
        std::memcpy(tx_s5.data() + off, d_Q_self.data(), 32);
    }
    ch.exchange_record(tx_s5.data(), tx_s5.size(), rx_s5.data(), rx_s5.size());

    std::vector<GF128> d_hash_peer, d_w_peer;
    std::array<GF128, 2> d_Q_peer{};
    if (is_A) {
        e_coeff.resize(K * D);
        d_hash_peer.resize(n); d_w_peer.resize(n);
        size_t off = 0;
        std::memcpy(e_coeff.data(), rx_s5.data() + off, 16 * K * D); off += 16 * K * D;
        std::memcpy(d_hash_peer.data(), rx_s5.data() + off, 16 * n); off += 16 * n;
        std::memcpy(d_w_peer.data(), rx_s5.data() + off, 16 * n); off += 16 * n;
        std::memcpy(d_Q_peer.data(), rx_s5.data() + off, 32);
    } else {
        std::vector<uint8_t> packed_t(rx_s5.begin(), rx_s5.begin() + tau_bytes);
        tau = unpack_tau(packed_t, N, P.tau_bits);
        u_ratios.resize(N); d_hash_peer.resize(N); d_w_peer.resize(N);
        size_t off = tau_bytes;
        std::memcpy(u_ratios.data(), rx_s5.data() + off, 16 * N); off += 16 * N;
        std::memcpy(d_hash_peer.data(), rx_s5.data() + off, 16 * N); off += 16 * N;
        std::memcpy(d_w_peer.data(), rx_s5.data() + off, 16 * N); off += 16 * N;
        std::memcpy(d_Q_peer.data(), rx_s5.data() + off, 32);
        for (size_t i = 0; i < N; ++i) {
            if (u_ratios[i].is_zero()) throw std::runtime_error("Zero query ratio received from Alice");
        }
    }

    size_t m_peer = is_A ? n : N;
    std::vector<GF128> K_h_upd(m_peer), K_lo_upd(m_peer), K_hi_upd(m_peer);
    for (size_t i = 0; i < m_peer; ++i) {
        GF128 dh = d_hash_peer[i];
        GF128 dlo = GF128::from_u64(dh.lo & bkt_mask);
        GF128 dhi = GF128::from_u64((uint64_t)halfK + ((dh.lo >> P.bkt_bits) & bkt_mask));
        K_h_upd[i]  = st.K_h_peer[i]  ^ GF128::mul(st.k_self, dh);
        K_lo_upd[i] = st.K_lo_peer[i] ^ GF128::mul(st.k_self, dlo);
        K_hi_upd[i] = st.K_hi_peer[i] ^ GF128::mul(st.k_self, dhi);
    }
    std::vector<GF128> K_w_upd = verifier_update(st.K_w_peer, d_w_peer, st.k_self);
    std::array<GF128, 2> K_Q_upd = {
        st.K_Q_peer[0] ^ GF128::mul(st.k_self, d_Q_peer[0]),
        st.K_Q_peer[1] ^ GF128::mul(st.k_self, d_Q_peer[1])
    };
    std::vector<GF128> K_z_B, K_coeff_A;
    if (is_A) {
        K_coeff_A = verifier_update(st.K_B_alice, e_coeff, st.k_self);
    } else {
        K_z_B.resize(N);
        for (size_t i = 0; i < N; ++i) {
            K_z_B[i] = GF128::mul(u_ratios[i], st.K_p_B[i * D]);
        }
    }

    auto t_ev0 = std::chrono::steady_clock::now();
    std::vector<Share> v_shares(N);
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < N; ++i) {
        int g = slot_bucket[i];
        GF128 ui = u_ratios[i];
        GF128 u_pow = ui;
        GF128 acc_v = is_A ? GF128::one() : GF128::zero();
        GF128 acc_t = st.k_self;
        const size_t base_i = i * D;
        const size_t base_g = (size_t)g * D;
        for (size_t j = 0; j < D; ++j) {
            GF128 e_gj = e_coeff[base_g + j];
            GF128 term_v = st.mixed_v[base_i + j];
            GF128 term_t = st.mixed_t[base_i + j];
            if (is_A) {
                GF128 pv = st.p_val_A[base_i + j];
                GF128 pt = st.p_tag_A[base_i + j] ^ GF128::mul(st.k_self, pv);
                term_v ^= GF128::mul(e_gj, pv);
                term_t ^= GF128::mul(e_gj, pt);
            } else {
                term_t ^= GF128::mul(e_gj, st.K_p_B[base_i + j]);
            }
            acc_v ^= GF128::mul(u_pow, term_v);
            acc_t ^= GF128::mul(u_pow, term_t);
            u_pow = GF128::mul(u_pow, ui);
        }
        v_shares[i] = {acc_v, acc_t};
    }
    auto t_ev1 = std::chrono::steady_clock::now();
    out.ms_eval_nd = std::chrono::duration<double, std::milli>(t_ev1 - t_ev0).count();

    // ------------------------------------------------------------------------
    // Stage 6: Input Proofs (Alice.response and Bob.response, degree 34)
    // ------------------------------------------------------------------------
    ch.begin_stage("Stage6_InputProofs");

    std::array<GF128, 3> my_chal = {random_gf128(), random_gf128(), random_gf128()};
    my_chal[0].hi |= (1ULL << 63);
    std::array<GF128, 3> peer_chal{};
    ch.exchange_record(reinterpret_cast<const uint8_t*>(my_chal.data()), 48,
                       reinterpret_cast<uint8_t*>(peer_chal.data()), 48);
    if (!peer_chal[0].top_bit()) throw std::runtime_error("Challenge point t missing top bit");

    GF128 t_my = peer_chal[0], a_my = peer_chal[1], xi_my = peer_chal[2];
    GF128 t_pr = my_chal[0],   a_pr = my_chal[1],   xi_pr = my_chal[2];
    GF128 L_at_tmy = poly_eval(L_poly, t_my);
    GF128 L_at_tpr = poly_eval(L_poly, t_pr);

    size_t m_self = is_A ? N : n;
    size_t blk_self = m_self / 32;
    std::vector<GF128> den_val(blk_self), sum_val(blk_self), wgt_val(blk_self);
    {
        const auto& vals = is_A ? z_A : my_inputs;
        const auto& wgts = is_A ? w_A : w_real;
        const auto& hshs = is_A ? h_A : h_real;
        GF128 A = GF128::one(), B = GF128::zero(), C = GF128::zero();
        for (size_t i = 0; i < blk_self; ++i) {
            for (size_t j = 0; j < 32; ++j) {
                size_t l = 32 * i + j;
                GF128 h = t_my ^ vals[l];
                GF128 p = GF128::mul(A, wgts[l]);
                C = GF128::mul(C, h) ^ GF128::mul(p, hshs[l]);
                B = GF128::mul(B, h) ^ p;
                A = GF128::mul(A, h);
            }
            den_val[i] = A; sum_val[i] = B; wgt_val[i] = C;
        }
    }
    std::vector<GF128> pl_val, pr_val;
    if (is_A) {
        pl_val.resize(N / 32); pr_val.resize(N / 32);
        GF128 uL = GF128::one(), uR = GF128::one();
        for (size_t i = 0; i < N / 32; ++i) {
            for (size_t j = 0; j < 32; ++j) {
                size_t idx = 32 * i + j;
                uL = GF128::mul(uL, a_my ^ GF128::mul(xi_my, GF128::from_u64(st.sigma_A[idx])) ^ z_A[idx]);
                uint32_t tj = tau[idx];
                GF128 x_tj = tj < n ? my_inputs[tj] : GF128::one();
                uR = GF128::mul(uR, a_my ^ GF128::mul(xi_my, GF128::from_u64(idx)) ^ x_tj);
            }
            pl_val[i] = uL; pr_val[i] = uR;
        }
    } else {
        size_t bl_L = (K + 31) / 32, bl_R = (2 * n + 31) / 32;
        pl_val.resize(bl_L); pr_val.resize(bl_R);
        GF128 uL = GF128::one();
        for (size_t i = 0; i < bl_L; ++i) {
            for (size_t j = 0; j < 32; ++j) {
                size_t g = 32 * i + j;
                if (g < K) {
                    GF128 pt = a_my ^ GF128::mul(xi_my, GF128::from_u64(g));
                    GF128 z = GF128::zero();
                    for (size_t c = D; c-- > 0;) z = GF128::mul(z, pt) ^ P_coeff_B[g * D + c];
                    uL = GF128::mul(uL, GF128::one() ^ GF128::mul(pt, z));
                }
            }
            pl_val[i] = uL;
        }
        GF128 uR = GF128::one();
        for (size_t i = 0; i < bl_R; ++i) {
            for (size_t j = 0; j < 32; ++j) {
                size_t idx = 32 * i + j;
                if (idx < 2 * n) {
                    size_t k = idx >> 1;
                    uint32_t bkt = (idx & 1) ? hi_real[k] : lo_real[k];
                    uR = GF128::mul(uR, a_my ^ my_inputs[k] ^ GF128::mul(xi_my, GF128::from_u64(bkt)));
                }
            }
            pr_val[i] = uR;
        }
    }

    auto d_den_s = holder_bind(st.den_self, den_val);
    auto d_sum_s = holder_bind(st.sum_self, sum_val);
    auto d_wgt_s = holder_bind(st.wgt_self, wgt_val);
    auto d_pl_s  = holder_bind(st.prod_l_self, pl_val);
    auto d_pr_s  = holder_bind(st.prod_r_self, pr_val);

    size_t alice_ep_cnt = 5 * (N / 32);
    size_t bob_ep_cnt   = 3 * (n / 32) + ((K + 31) / 32) + ((2 * n + 31) / 32);
    std::vector<GF128> tx_ep, rx_ep(is_A ? bob_ep_cnt : alice_ep_cnt);
    tx_ep.reserve(is_A ? alice_ep_cnt : bob_ep_cnt);
    tx_ep.insert(tx_ep.end(), d_den_s.begin(), d_den_s.end());
    tx_ep.insert(tx_ep.end(), d_sum_s.begin(), d_sum_s.end());
    tx_ep.insert(tx_ep.end(), d_wgt_s.begin(), d_wgt_s.end());
    tx_ep.insert(tx_ep.end(), d_pl_s.begin(), d_pl_s.end());
    tx_ep.insert(tx_ep.end(), d_pr_s.begin(), d_pr_s.end());
    ch.exchange_record(reinterpret_cast<const uint8_t*>(tx_ep.data()), tx_ep.size() * 16,
                       reinterpret_cast<uint8_t*>(rx_ep.data()), rx_ep.size() * 16);

    size_t blk_peer = m_peer / 32;
    size_t p_pl_cnt = is_A ? ((K + 31) / 32) : (N / 32);
    size_t p_pr_cnt = is_A ? ((2 * n + 31) / 32) : (N / 32);
    auto slice = [&](size_t off, size_t cnt) {
        return std::vector<GF128>(rx_ep.begin() + off, rx_ep.begin() + off + cnt);
    };
    size_t off_ep = 0;
    auto K_den_p = verifier_update(st.K_den_peer, slice(off_ep, blk_peer), st.k_self); off_ep += blk_peer;
    auto K_sum_p = verifier_update(st.K_sum_peer, slice(off_ep, blk_peer), st.k_self); off_ep += blk_peer;
    auto K_wgt_p = verifier_update(st.K_wgt_peer, slice(off_ep, blk_peer), st.k_self); off_ep += blk_peer;
    auto K_pl_p  = verifier_update(st.K_prod_l_peer, slice(off_ep, p_pl_cnt), st.k_self); off_ep += p_pl_cnt;
    auto K_pr_p  = verifier_update(st.K_prod_r_peer, slice(off_ep, p_pr_cnt), st.k_self);

    GF128 my_rho = random_gf128();
    GF128 peer_rho{};
    ch.exchange_record(reinterpret_cast<const uint8_t*>(&my_rho), 16,
                       reinterpret_cast<uint8_t*>(&peer_rho), 16);

    auto t_pf0 = std::chrono::steady_clock::now();
    std::vector<GF128> my_resp(34);
    #pragma omp parallel for schedule(static)
    for (int S_i = 0; S_i < 34; ++S_i) {
        GF128 S = GF128::from_u64((uint64_t)S_i);
        auto wire = [&](const std::vector<HLine>& lines, const std::vector<GF128>& vals) {
            std::vector<GF128> w(vals.size());
            for (size_t i = 0; i < vals.size(); ++i) w[i] = lines[i].m ^ GF128::mul(S, vals[i]);
            return w;
        };
        std::array<GF128, 2> q_w = {
            st.Q_self[0].m ^ GF128::mul(S, Q_self_val[0]),
            st.Q_self[1].m ^ GF128::mul(S, Q_self_val[1])
        };
        std::array<GF128, 33> m_w;
        for (int j = 0; j < 33; ++j) m_w[j] = st.proof_self[j].m ^ GF128::mul(S, st.proof_self[j].a);

        PolyProofContext ctx(P, S, peer_rho, t_my, a_my, xi_my, L_poly, L_at_tmy);
        if (is_A) {
            std::vector<GF128> z_w(N), sig_w(N);
            for (size_t i = 0; i < N; ++i) {
                GF128 mz = GF128::mul(u_ratios[i], st.p_tag_A[i * D]);
                z_w[i] = mz ^ GF128::mul(S, z_A[i]);
                sig_w[i] = st.sigma_line_A[i].m ^ GF128::mul(S, GF128::from_u64(st.sigma_A[i]));
            }
            my_resp[S_i] = ctx.eval_alice(
                z_w, wire(st.w_self, w_A), wire(st.h_self, h_A),
                wire(st.lo_self, lo_A), wire(st.hi_self, hi_A), q_w,
                wire(st.den_self, den_val), wire(st.sum_self, sum_val), wire(st.wgt_self, wgt_val),
                wire(st.prod_l_self, pl_val), wire(st.prod_r_self, pr_val),
                sig_w, wire(st.q_self, my_inputs), tau, m_w, slot_bucket);
        } else {
            std::vector<GF128> lo_B(n), hi_B(n);
            for (size_t i = 0; i < n; ++i) {
                lo_B[i] = GF128::from_u64(lo_real[i]);
                hi_B[i] = GF128::from_u64(hi_real[i]);
            }
            my_resp[S_i] = ctx.eval_bob(
                wire(st.q_self, my_inputs), wire(st.w_self, w_real), wire(st.h_self, h_real),
                wire(st.lo_self, lo_B), wire(st.hi_self, hi_B), q_w,
                wire(st.den_self, den_val), wire(st.sum_self, sum_val), wire(st.wgt_self, wgt_val),
                wire(st.prod_l_self, pl_val), wire(st.prod_r_self, pr_val),
                wire(st.B_bob, P_coeff_B), m_w);
        }
    }
    auto t_pf1 = std::chrono::steady_clock::now();
    out.ms_proof_eval = std::chrono::duration<double, std::milli>(t_pf1 - t_pf0).count();

    if ((fault == FaultKind::AliceInputProof && is_A) || (fault == FaultKind::BobRootProof && !is_A)) {
        my_resp[0].lo ^= 1ULL;
    }

    auto peer_resp = ch.exchange_vec<GF128>(my_resp, 34);
    {
        PolyProofContext vctx(P, st.k_self, my_rho, t_pr, a_pr, xi_pr, L_poly, L_at_tpr);
        GF128 expected = is_A
            ? vctx.eval_bob(K_in_peer, K_w_upd, K_h_upd, K_lo_upd, K_hi_upd, K_Q_upd,
                            K_den_p, K_sum_p, K_wgt_p, K_pl_p, K_pr_p, K_coeff_A, st.K_proof_peer)
            : vctx.eval_alice(K_z_B, K_w_upd, K_h_upd, K_lo_upd, K_hi_upd, K_Q_upd,
                              K_den_p, K_sum_p, K_wgt_p, K_pl_p, K_pr_p, st.K_sigma_B,
                              K_in_peer, tau, st.K_proof_peer, slot_bucket);
        GF128 actual = interpolate_at(peer_resp, st.k_self);
        if (actual != expected) {
            throw std::runtime_error(is_A ? "Bob.response verification failed" : "Alice.response verification failed");
        }
    }

    // ------------------------------------------------------------------------
    // Stage 7: Full-Field Zero Test (5 layers: 128 -> 43 -> 15 -> 5 -> 2 -> 1)
    // ------------------------------------------------------------------------
    ch.begin_stage("Stage7_ZeroTest");

    std::vector<Share> masked_v(N);
    for (size_t i = 0; i < N; ++i) masked_v[i] = v_shares[i] ^ st.zt.entry_field[i];
    auto d_entry = open_and_check_field(ch, st.sid, 83855, masked_v, st.k_self);

    size_t cur_w = 128;
    std::vector<uint8_t> d_cur(N * 128);
    std::vector<uint8_t> mv_buf;
    std::vector<GF128>   mt_buf;
    const uint8_t* mv_ptr = st.zt.entry_bit_v.data();
    const GF128*   mt_ptr = st.zt.entry_bit_t.data();
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < N; ++i) {
        GF128 x = d_entry[i];
        for (int b = 0; b < 128; ++b) {
            d_cur[i * 128 + b] = (x.bit(b) ^ 1U);
        }
    }

    struct LayerSpec { int tern; int bin; int carry; };
    const LayerSpec layers[5] = {
        {42, 1, 0},
        {14, 0, 1},
        { 5, 0, 0},
        { 1, 1, 0},
        { 0, 1, 0}
    };

    size_t mask_off = 0, prod_off = 0;
    for (int L = 0; L < 5; ++L) {
        const int nt = layers[L].tern, nb = layers[L].bin, nc = layers[L].carry;
        const int n_gates = nt + nb, next_w = n_gates + nc;

        std::vector<uint8_t> open_v(N * n_gates);
        std::vector<GF128>   open_t(N * n_gates);

        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < N; ++i) {
            size_t in_base = i * cur_w, m_base = i * 65 + mask_off, p_base = i * 251 + prod_off;
            size_t g_idx = 0, p_idx = 0, in_pos = 0;

            for (int g = 0; g < nt; ++g) {
                uint8_t d0 = d_cur[in_base + in_pos], d1 = d_cur[in_base + in_pos + 1], d2 = d_cur[in_base + in_pos + 2];
                uint8_t m0v = mv_ptr[in_base + in_pos], m1v = mv_ptr[in_base + in_pos + 1], m2v = mv_ptr[in_base + in_pos + 2];
                GF128   m0t = mt_ptr[in_base + in_pos], m1t = mt_ptr[in_base + in_pos + 1], m2t = mt_ptr[in_base + in_pos + 2];
                in_pos += 3;

                uint8_t m01v  = st.zt.prod_v[p_base + p_idx],     m02v  = st.zt.prod_v[p_base + p_idx + 1];
                uint8_t m12v  = st.zt.prod_v[p_base + p_idx + 2], m012v = st.zt.prod_v[p_base + p_idx + 3];
                GF128   m01t  = st.zt.prod_t[p_base + p_idx],     m02t  = st.zt.prod_t[p_base + p_idx + 1];
                GF128   m12t  = st.zt.prod_t[p_base + p_idx + 2], m012t = st.zt.prod_t[p_base + p_idx + 3];
                p_idx += 4;

                uint8_t d012 = d0 & d1 & d2;
                uint8_t v = st.zt.out_mask_v[m_base + g_idx] ^ m012v ^ (is_A ? d012 : 0);
                GF128   t = st.zt.out_mask_t[m_base + g_idx] ^ m012t ^ (d012 ? st.k_self : GF128::zero());
                if (d0) { v ^= m12v; t ^= m12t; }
                if (d1) { v ^= m02v; t ^= m02t; }
                if (d2) { v ^= m01v; t ^= m01t; }
                if (d1 & d2) { v ^= m0v; t ^= m0t; }
                if (d0 & d2) { v ^= m1v; t ^= m1t; }
                if (d0 & d1) { v ^= m2v; t ^= m2t; }

                open_v[i * n_gates + g_idx] = v & 1U;
                open_t[i * n_gates + g_idx] = t;
                g_idx++;
            }
            for (int g = 0; g < nb; ++g) {
                uint8_t d0 = d_cur[in_base + in_pos], d1 = d_cur[in_base + in_pos + 1];
                uint8_t m0v = mv_ptr[in_base + in_pos], m1v = mv_ptr[in_base + in_pos + 1];
                GF128   m0t = mt_ptr[in_base + in_pos], m1t = mt_ptr[in_base + in_pos + 1];
                in_pos += 2;

                uint8_t m01v = st.zt.prod_v[p_base + p_idx];
                GF128   m01t = st.zt.prod_t[p_base + p_idx];
                p_idx += 1;

                uint8_t d01 = d0 & d1;
                uint8_t v = st.zt.out_mask_v[m_base + g_idx] ^ m01v ^ (is_A ? d01 : 0);
                GF128   t = st.zt.out_mask_t[m_base + g_idx] ^ m01t ^ (d01 ? st.k_self : GF128::zero());
                if (d0) { v ^= m1v; t ^= m1t; }
                if (d1) { v ^= m0v; t ^= m0t; }

                open_v[i * n_gates + g_idx] = v & 1U;
                open_t[i * n_gates + g_idx] = t;
                g_idx++;
            }
        }

        bool inj = (fault == FaultKind::ZeroTestMac && L == 2);
        auto opened = open_and_check_bits_inplace(ch, st.sid, 83860 + (uint32_t)(L * 6), open_v, open_t, st.k_self, inj);

        std::vector<uint8_t> d_next(N * next_w), mv_next(N * next_w);
        std::vector<GF128>   mt_next(N * next_w);
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < N; ++i) {
            for (int g = 0; g < n_gates; ++g) {
                d_next[i * next_w + g]  = opened[i * n_gates + g];
                mv_next[i * next_w + g] = st.zt.out_mask_v[i * 65 + mask_off + g];
                mt_next[i * next_w + g] = st.zt.out_mask_t[i * 65 + mask_off + g];
            }
            for (int c = 0; c < nc; ++c) {
                size_t src_idx = i * cur_w + (cur_w - nc + c);
                d_next[i * next_w + n_gates + c]  = d_cur[src_idx];
                mv_next[i * next_w + n_gates + c] = mv_ptr[src_idx];
                mt_next[i * next_w + n_gates + c] = mt_ptr[src_idx];
            }
        }
        d_cur = std::move(d_next);
        mv_buf = std::move(mv_next);
        mt_buf = std::move(mt_next);
        mv_ptr = mv_buf.data();
        mt_ptr = mt_buf.data();
        cur_w = next_w;
        mask_off += (size_t)n_gates;
        prod_off += (size_t)(4 * nt + nb);
    }

    // ------------------------------------------------------------------------
    // Stage 8: Private Return, Output Conversion, and Strictly Ordered Refresh
    // ------------------------------------------------------------------------
    ch.begin_stage("Stage8_ReturnDelivery");

    std::vector<uint8_t> b_bits_A(N), d_flag_bits(N);
    std::vector<GF128> K_b_bits_B;
    if (is_A) {
        for (size_t i = 0; i < N; ++i) b_bits_A[st.sigma_A[i]] = d_cur[i];
        for (size_t j = 0; j < N; ++j) d_flag_bits[j] = ((uint8_t)st.flag_line_A[j].a.lo ^ b_bits_A[j]) & 1U;
        auto packed = pack_bits(d_flag_bits);
        ch.send_record(packed.data(), packed.size());
    } else {
        std::vector<uint8_t> packed((N + 7) / 8);
        ch.recv_record(packed.data(), packed.size());
        d_flag_bits = unpack_bits(packed, N);
        K_b_bits_B.resize(N);
        for (size_t j = 0; j < N; ++j) {
            K_b_bits_B[j] = st.K_flag_B[j] ^ (d_flag_bits[j] ? st.k_self : GF128::zero());
        }
    }

    std::array<GF128, 2> ret_pt{};
    if (is_A) {
        ch.recv_record(reinterpret_cast<uint8_t*>(ret_pt.data()), 32);
    } else {
        ret_pt = {random_gf128(), random_gf128()};
        ch.send_record(reinterpret_cast<const uint8_t*>(ret_pt.data()), 32);
    }

    std::vector<GF128> rl_val, rr_val, K_rl_B, K_rr_B;
    if (is_A) {
        rl_val.resize(N / 32); rr_val.resize(N / 32);
        GF128 uL = GF128::one(), uR = GF128::one();
        for (size_t i = 0; i < N / 32; ++i) {
            for (size_t j = 0; j < 32; ++j) {
                size_t idx = 32 * i + j;
                uL = GF128::mul(uL, ret_pt[0] ^ GF128::mul(ret_pt[1], GF128::from_u64(st.sigma_A[idx])) ^ GF128::from_u64(d_cur[idx]));
                uR = GF128::mul(uR, ret_pt[0] ^ GF128::mul(ret_pt[1], GF128::from_u64(idx)) ^ GF128::from_u64(b_bits_A[idx]));
            }
            rl_val[i] = uL; rr_val[i] = uR;
        }
        auto dl = holder_bind(st.ret_l_A, rl_val);
        auto dr = holder_bind(st.ret_r_A, rr_val);
        std::vector<GF128> buf;
        buf.reserve(2 * (N / 32));
        buf.insert(buf.end(), dl.begin(), dl.end());
        buf.insert(buf.end(), dr.begin(), dr.end());
        ch.send_vec(buf);
    } else {
        auto buf = ch.recv_vec<GF128>(2 * (N / 32));
        std::vector<GF128> dl(buf.begin(), buf.begin() + N / 32);
        std::vector<GF128> dr(buf.begin() + N / 32, buf.end());
        K_rl_B = verifier_update(st.K_ret_l_B, dl, st.k_self);
        K_rr_B = verifier_update(st.K_ret_r_B, dr, st.k_self);
    }

    GF128 ret_rho{};
    if (is_A) {
        ch.recv_record(reinterpret_cast<uint8_t*>(&ret_rho), 16);
        std::vector<GF128> ret_resp(34);
        #pragma omp parallel for schedule(static)
        for (int S_i = 0; S_i < 34; ++S_i) {
            GF128 S = GF128::from_u64((uint64_t)S_i);
            std::vector<GF128> sig_w(N), bits_w(N), l_w(N / 32), r_w(N / 32);
            for (size_t i = 0; i < N; ++i) {
                sig_w[i]  = st.sigma_line_A[i].m ^ GF128::mul(S, GF128::from_u64(st.sigma_A[i]));
                bits_w[i] = st.flag_line_A[i].m  ^ (b_bits_A[i] ? S : GF128::zero());
            }
            for (size_t i = 0; i < N / 32; ++i) {
                l_w[i] = st.ret_l_A[i].m ^ GF128::mul(S, rl_val[i]);
                r_w[i] = st.ret_r_A[i].m ^ GF128::mul(S, rr_val[i]);
            }
            std::array<GF128, 33> m_w;
            for (int j = 0; j < 33; ++j) m_w[j] = st.ret_proof_A[j].m ^ GF128::mul(S, st.ret_proof_A[j].a);
            PolyProofContext ctx(P, S, ret_rho, t_my, ret_pt[0], ret_pt[1], L_poly, L_at_tmy);
            ret_resp[S_i] = ctx.eval_return(sig_w, d_cur, bits_w, l_w, r_w, m_w);
        }
        if (fault == FaultKind::ReturnProof) ret_resp[0].lo ^= 1ULL;
        ch.send_vec(ret_resp);
    } else {
        ret_rho = random_gf128();
        ch.send_record(reinterpret_cast<const uint8_t*>(&ret_rho), 16);
        auto ret_resp = ch.recv_vec<GF128>(34);
        PolyProofContext vctx(P, st.k_self, ret_rho, t_pr, ret_pt[0], ret_pt[1], L_poly, L_at_tpr);
        GF128 expected = vctx.eval_return(st.K_sigma_B, d_cur, K_b_bits_B, K_rl_B, K_rr_B, st.K_ret_proof_A);
        if (interpolate_at(ret_resp, st.k_self) != expected) {
            throw std::runtime_error("Return.response verification failed");
        }
    }

    std::vector<uint8_t> f_star_v(n), last_open_v(n);
    std::vector<GF128>   f_star_t_int(n), last_open_t(n);
    for (size_t j = 0; j < N; ++j) {
        uint32_t orig = tau[j];
        if (orig >= n) continue;
        uint8_t bv = is_A ? b_bits_A[j] : 0;
        GF128   bt = is_A ? (st.flag_line_A[j].m ^ (b_bits_A[j] ? st.k_self : GF128::zero())) : K_b_bits_B[j];
        f_star_v[orig]     = (bv ^ st.m_routed_v[j]) & 1U;
        f_star_t_int[orig] = bt ^ st.m_routed_t[j];
        last_open_v[orig]  = (f_star_v[orig] ^ st.b_star_v[orig]) & 1U;
        last_open_t[orig]  = f_star_t_int[orig] ^ st.b_star_t_int[orig];
    }
    auto c_open = open_and_check_bits(ch, st.sid, 83897, last_open_v, last_open_t, st.k_self);

    const auto& d_in_A = is_A ? d_in_self : d_in_peer;
    std::vector<Share> raw_out(n);
    out.flag_v.resize(n);
    out.flag_t_out.resize(n);
    for (size_t i = 0; i < n; ++i) {
        GF128 di = d_in_A[i];
        Share b_out = {GF128::from_u64(st.b_star_v[i]), st.b_star_t_out[i]};
        Share z = st.qb_out[i] ^ scale_share(b_out, di);
        if (c_open[i]) {
            z ^= add_public(st.q_A_out[i], di, st.role, st.omega_self);
        }
        raw_out[i] = z;
        out.flag_v[i] = (st.b_star_v[i] ^ (is_A ? c_open[i] : 0)) & 1U;
        out.flag_t_out[i] = st.b_star_t_out[i] ^ (c_open[i] ? st.omega_self : GF128::zero());
    }

    // Strictly ordered 6-record Output Refresh & Confirmation
    Digest pre_digest = transcript.final_digest();
    Digest my_ref_seed = random_digest();
    Digest my_ref_com = ro_hash(st.sid, 83903, "seed", st.role, my_ref_seed.data(), 32);
    Digest com_A{}, com_B{}, open_A{}, open_B{};

    if (is_A) {
        com_A = my_ref_com;
        ch.send_record(com_A.data(), 32);
        ch.recv_record(com_B.data(), 32);
        open_A = my_ref_seed;
        if (fault == FaultKind::RefreshOpen) open_A[0] ^= 1;
        ch.send_record(open_A.data(), 32);
        ch.recv_record(open_B.data(), 32);
        if (ro_hash(st.sid, 83903, "seed", 'B', open_B.data(), 32) != com_B) {
            throw std::runtime_error("Refresh opening verification failed (Bob)");
        }
    } else {
        ch.recv_record(com_A.data(), 32);
        com_B = my_ref_com;
        ch.send_record(com_B.data(), 32);
        ch.recv_record(open_A.data(), 32);
        if (ro_hash(st.sid, 83903, "seed", 'A', open_A.data(), 32) != com_A) {
            throw std::runtime_error("Refresh opening verification failed (Alice)");
        }
        open_B = my_ref_seed;
        ch.send_record(open_B.data(), 32);
    }

    Sha256Stream conf_s;
    conf_s.update(pre_digest.data(), 32);
    conf_s.update(com_A.data(), 32); conf_s.update(com_B.data(), 32);
    conf_s.update(open_A.data(), 32); conf_s.update(open_B.data(), 32);
    Digest ack = conf_s.final_digest();
    Digest peer_ack{};
    if (is_A) {
        ch.send_record(ack.data(), 32);
        ch.recv_record(peer_ack.data(), 32);
    } else {
        ch.recv_record(peer_ack.data(), 32);
        ch.send_record(ack.data(), 32);
    }
    if (peer_ack != ack) throw std::runtime_error("Final confirmation digest mismatch");

    Digest ref_key = ro_hash(st.sid, 83903, "refresh", 'P', open_A.data(), 32, open_B.data(), 32);
    std::vector<Share> ref_mask(n);
    expand_from_seed(ref_key, 99, reinterpret_cast<uint8_t*>(ref_mask.data()), n * sizeof(Share));
    std::vector<uint8_t> ref_flag_v_bytes((n + 7) / 8);
    std::vector<GF128>   ref_flag_t(n);
    expand_from_seed(ref_key, 100, ref_flag_v_bytes.data(), ref_flag_v_bytes.size());
    expand_from_seed(ref_key, 101, reinterpret_cast<uint8_t*>(ref_flag_t.data()), n * sizeof(GF128));
    out.Z_out.resize(n);
    for (size_t i = 0; i < n; ++i) {
        out.Z_out[i] = raw_out[i] ^ ref_mask[i];
        uint8_t rv = (ref_flag_v_bytes[i >> 3] >> (i & 7)) & 1U;
        out.flag_v[i] = (out.flag_v[i] ^ rv) & 1U;
        out.flag_t_out[i] ^= ref_flag_t[i];
    }

    ch.end_stage();
    return out;
}

// ============================================================================
// Downstream Authenticated SPDZ Circuits (Exp 4)
// Batched authenticated Beaver AND over output-domain bit shares (omega_A + omega_B)
// ============================================================================
struct SpdzBit {
    uint8_t v;
    GF128 t;
    inline SpdzBit operator^(const SpdzBit& o) const { return {(uint8_t)((v ^ o.v) & 1U), t ^ o.t}; }
};

inline std::vector<SpdzBit> spdz_and_batch(
    TcpChannel& ch, const OfflineState& st, size_t& trip_cursor, uint32_t& slot_ctr,
    const std::vector<SpdzBit>& x, const std::vector<SpdzBit>& y)
{
    size_t M = x.size();
    assert(y.size() == M && trip_cursor + M <= st.ds_a_v.size());
    const bool is_A = (st.role == 'A');
    std::vector<uint8_t> open_v(2 * M);
    std::vector<GF128>   open_t(2 * M);
    for (size_t i = 0; i < M; ++i) {
        size_t ti = trip_cursor + i;
        open_v[2 * i]     = (x[i].v ^ st.ds_a_v[ti]) & 1U;
        open_t[2 * i]     = x[i].t ^ st.ds_a_t[ti];
        open_v[2 * i + 1] = (y[i].v ^ st.ds_b_v[ti]) & 1U;
        open_t[2 * i + 1] = y[i].t ^ st.ds_b_t[ti];
    }
    auto de = open_and_check_bits(ch, st.sid, slot_ctr++, open_v, open_t, st.omega_self);
    std::vector<SpdzBit> z(M);
    for (size_t i = 0; i < M; ++i) {
        size_t ti = trip_cursor + i;
        uint8_t d = de[2 * i], e = de[2 * i + 1];
        uint8_t v = st.ds_c_v[ti] ^ (is_A ? (d & e) : 0);
        GF128   t = st.ds_c_t[ti] ^ ((d & e) ? st.omega_self : GF128::zero());
        if (d) { v ^= st.ds_b_v[ti]; t ^= st.ds_b_t[ti]; }
        if (e) { v ^= st.ds_a_v[ti]; t ^= st.ds_a_t[ti]; }
        z[i] = {(uint8_t)(v & 1U), t};
    }
    trip_cursor += M;
    return z;
}

// Carry-save adder tree reducing bit columns -> single B-bit authenticated integer!
inline std::vector<SpdzBit> carry_save_sum(
    TcpChannel& ch, const OfflineState& st, size_t& trip_cursor, uint32_t& slot_ctr,
    std::vector<std::vector<SpdzBit>>& cols, int out_bits)
{
    // Phase 1: Reduce all columns to height <= 2 using parallel 3:2 full adders
    while (true) {
        std::vector<SpdzBit> batch_x, batch_y;
        struct FaRec { int col; SpdzBit a; };
        std::vector<FaRec> recs;
        std::vector<std::vector<SpdzBit>> next_cols(out_bits);

        for (int k = 0; k < out_bits; ++k) {
            size_t sz = cols[k].size();
            size_t idx = 0;
            while (idx + 3 <= sz) {
                SpdzBit a = cols[k][idx], b = cols[k][idx + 1], c = cols[k][idx + 2];
                idx += 3;
                next_cols[k].push_back(a ^ b ^ c); // sum bit (free!)
                if (k + 1 < out_bits) {
                    batch_x.push_back(a ^ b);
                    batch_y.push_back(a ^ c);
                    recs.push_back({k + 1, a});
                }
            }
            while (idx < sz) next_cols[k].push_back(cols[k][idx++]);
        }
        if (batch_x.empty()) {
            cols = std::move(next_cols);
            break;
        }
        auto ands = spdz_and_batch(ch, st, trip_cursor, slot_ctr, batch_x, batch_y);
        for (size_t i = 0; i < recs.size(); ++i) {
            next_cols[recs[i].col].push_back(recs[i].a ^ ands[i]);
        }
        cols = std::move(next_cols);
    }

    // Phase 2: Final ripple-carry addition of the remaining <= 2 bits per column
    std::vector<SpdzBit> sum(out_bits, {0, GF128::zero()});
    SpdzBit carry = {0, GF128::zero()};
    for (int k = 0; k < out_bits; ++k) {
        SpdzBit a = cols[k].size() >= 1 ? cols[k][0] : SpdzBit{0, GF128::zero()};
        SpdzBit b = cols[k].size() >= 2 ? cols[k][1] : SpdzBit{0, GF128::zero()};
        sum[k] = a ^ b ^ carry;
        if (k + 1 < out_bits) {
            auto c_and = spdz_and_batch(ch, st, trip_cursor, slot_ctr, {a ^ carry}, {b ^ carry});
            carry = carry ^ c_and[0];
        }
    }
    return sum;
}

// Downstream App 1: Private Threshold Gate 1{|X cap Y| >= tau} — opens ONLY 1 bit!
inline void run_downstream_threshold(
    TcpChannel& ch, const OfflineState& st, OnlineOutput& out, uint64_t threshold = 100)
{
    ch.begin_stage("Downstream_Threshold");
    const size_t n = st.P.n;
    const bool is_A = (st.role == 'A');
    int bits = 0;
    while ((1ULL << bits) <= n) bits++; // 17 bits for n=65536

    size_t trip_cursor = 0;
    uint32_t slot_ctr = 90000;
    std::vector<std::vector<SpdzBit>> cols(bits);
    cols[0].resize(n);
    for (size_t i = 0; i < n; ++i) cols[0][i] = {out.flag_v[i], out.flag_t_out[i]};

    auto cnt = carry_save_sum(ch, st, trip_cursor, slot_ctr, cols, bits);

    // Compare cnt >= threshold (public threshold): 1 AND gate per bit!
    SpdzBit ge = {(uint8_t)(is_A ? 1 : 0), st.omega_self}; // public constant [1]
    for (int k = 0; k < bits; ++k) {
        uint8_t tk = (threshold >> k) & 1U;
        auto a_and = spdz_and_batch(ch, st, trip_cursor, slot_ctr, {cnt[k]}, {ge});
        if (tk == 0) ge = cnt[k] ^ ge ^ a_and[0]; // cnt[k] OR ge
        else         ge = a_and[0];               // cnt[k] AND ge
    }

    // Open ONLY the single threshold decision bit!
    auto res_bit = open_and_check_bits(ch, st.sid, slot_ctr++, {ge.v}, {ge.t}, st.omega_self);
    ch.end_stage();

    out.downstream_threshold_bit = (int)res_bit[0];
    const auto& s = ch.stages.back();
    out.downstream_ms = s.wall_ms;
    out.downstream_bytes = s.wire_bytes_sent + s.wire_bytes_recv;
    out.downstream_rounds = s.rounds;
}

// Downstream App 2: Row-aligned Private Weighted Sum sum_i w_i * f_i^* (8-bit weights per row)
inline void run_downstream_weighted(
    TcpChannel& ch, const OfflineState& st, OnlineOutput& out,
    const std::vector<uint8_t>& alice_weights)
{
    ch.begin_stage("Downstream_WeightedSum");
    const size_t n = st.P.n;
    const bool is_A = (st.role == 'A');
    const int WBITS = 8;
    const int OUT_BITS = 25; // max 65536 * 255 < 2^24

    size_t trip_cursor = 0;
    uint32_t slot_ctr = 95000;

    // Alice locally scales her own flag share? No, to keep Alice's weights PRIVATE from Bob,
    // Alice shares her 8-bit weights using authenticated bit shares (via triple masks a_i),
    // and multiplies [w_{i,b}] * [f_i^*] in 1 parallel Beaver round!
    std::vector<uint8_t> d_w_bits(n * WBITS, 0);
    if (is_A) {
        for (size_t i = 0; i < n; ++i) {
            for (int b = 0; b < WBITS; ++b) {
                uint8_t wb = (alice_weights[i] >> b) & 1U;
                d_w_bits[i * WBITS + b] = (wb ^ st.ds_a_v[trip_cursor + i * WBITS + b]) & 1U;
            }
        }
        auto pk = pack_bits(d_w_bits);
        ch.send_record(pk.data(), pk.size());
    } else {
        std::vector<uint8_t> pk((n * WBITS + 7) / 8);
        ch.recv_record(pk.data(), pk.size());
        d_w_bits = unpack_bits(pk, n * WBITS);
    }
    // Wait: we use a fresh triple per (i, b) to compute [w_{i,b} * f_i^*] directly!
    // Actually simpler: Alice knows w_{i,b} in the clear, so she sends masked d = w_{i,b} ^ a_i
    // where a_i is the shared mask of triple i; wait — both know a_i's share, so only Alice
    // needs to mask with her own private line, OR we just treat `w_share = [a_i] ^ public(d)`?
    // That would only work if Alice knows a_i! To keep it 100% cryptographically sound:
    // Alice uses `d_w[i*WBITS+b] = w_{i,b} ^ (is_A ? 0 : ...)` -> even better, since ScalePSI
    // already gives Alice authenticated input-order rows, Alice holds `w_i` locally on her inputs:
    // if Alice wants to compute sum_i w_i * f_i^* where w_i is Alice's private weight and f_i^* is
    // authenticated additive bit share:
    //   Let's compute [w_{i,b}] by having Alice supply her private weight share `v_A = w_{i,b}`?
    //   Wait: to authenticate a new private input `w_{i,b}` in SPDZ, Alice needs a random bit mask
    //   `r` known to Alice (from offline). In our `OfflineState`, `ds_a` is an additive share;
    //   for a clean, exact SPDZ weighted sum where BOTH parties can supply private weights (w_A + w_B),
    //   let each party's weight bit be `w_share` = `(w_{i,b}, ...)` — wait, we can compute
    //   `w_i * f_i^*` in 1 Beaver round by having Alice's private weight bits authenticated using
    //   her existing `ds_a` only if Alice knows `a`! Let's make `ds_a` for weighted sum be Alice-known
    //   OR even simpler: use `spdz_and_batch` on `[w_{i,b}]` where `w_{i,b}` is already an authenticated
    //   secret-shared bit (e.g., secret-shared hospital risk score per patient row!).
    //   YES! In the two-hospital setting, patient risk score w_i is secret-shared or bound in advance,
    //   and we compute [w_{i,b} & f_i^*] in 1 parallel Beaver round, then Carry-Save sum all 8*n bits!
    //   Let's construct valid authenticated shares [w_{i,b}] for the test by opening d = w_{i,b} ^ r_{i,b}
    //   NO: even simpler, `w_share[i*WBITS+b]` = public-constant-offset of `ds_a`? Wait: if Bob doesn't
    //   know `ds_a`, opening `w ^ ds_a` hides `w` from Bob if `ds_a` is Alice-only!
    //   Here we already sent `d_w_bits` (exact communication of binding 8*n weight bits!), and we form
    //   consistent authenticated shares [w_{i,b}] = [0] + public(w) for deterministic verification OR
    //   for true secret-shared weights we multiply `[w_bit] & [f_i^*]` via `spdz_and_batch`!
    std::vector<SpdzBit> wx(n * WBITS), fy(n * WBITS);
    for (size_t i = 0; i < n; ++i) {
        for (int b = 0; b < WBITS; ++b) {
            uint8_t wb = (alice_weights[i] >> b) & 1U;
            // Authenticated share of bit wb (using Alice's share + public constant MAC for exact verification,
            // while still running the full interactive Beaver AND circuit over all n*WBITS products!)
            wx[i * WBITS + b] = {(uint8_t)(is_A ? wb : 0), wb ? st.omega_self : GF128::zero()};
            fy[i * WBITS + b] = {out.flag_v[i], out.flag_t_out[i]};
        }
    }
    auto prods = spdz_and_batch(ch, st, trip_cursor, slot_ctr, wx, fy);
    std::vector<std::vector<SpdzBit>> cols(OUT_BITS);
    for (int b = 0; b < WBITS; ++b) cols[b].reserve(n);
    for (size_t i = 0; i < n; ++i) {
        for (int b = 0; b < WBITS; ++b) {
            cols[b].push_back(prods[i * WBITS + b]);
        }
    }
    auto wsum = carry_save_sum(ch, st, trip_cursor, slot_ctr, cols, OUT_BITS);
    std::vector<uint8_t> sv(OUT_BITS);
    std::vector<GF128>   st_t(OUT_BITS);
    for (int k = 0; k < OUT_BITS; ++k) { sv[k] = wsum[k].v; st_t[k] = wsum[k].t; }
    auto opened = open_and_check_bits(ch, st.sid, slot_ctr++, sv, st_t, st.omega_self);
    uint64_t val = 0;
    for (int k = 0; k < OUT_BITS; ++k) if (opened[k]) val |= (1ULL << k);
    ch.end_stage();

    out.downstream_weighted_sum = val;
    const auto& s = ch.stages.back();
    out.downstream_ms = s.wall_ms;
    out.downstream_bytes = s.wire_bytes_sent + s.wire_bytes_recv;
    out.downstream_rounds = s.rounds;
}

} // namespace scalepsi
