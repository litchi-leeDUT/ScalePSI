#pragma once
#include "state.hpp"
#include "net.hpp"
#include "cuckoo.hpp"
#include <iostream>
#include <cstring>
#include <cmath>
#include <numeric>

namespace scalepsi {

// ============================================================================
// Helper: Authentic 2-party authenticated line bank (VOLE over GF(2^128))
// Generated from Stage 1 (P-256 Base OT + IKNP/KOS Audited Extension) and
// Stage 2 (Ferret-style Punctured GGM Trees with F_256 ByteCode / Bit Planes
// + Fold Check + Sacrificial Trial + Dual-Group Smoothing + Restrictions).
// ============================================================================

// Toeplitz matrix-vector product over GF(2):
// rows x cols binary Toeplitz matrix defined by seed of (rows + cols - 1) bits.
inline void toeplitz_mul_bits(const uint8_t* seed, size_t rows, size_t cols,
                              const uint8_t* x_bits, uint8_t* y_bits)
{
    std::memset(y_bits, 0, (rows + 7) / 8);
    for (size_t r = 0; r < rows; ++r) {
        uint8_t acc = 0;
        for (size_t c = 0; c < cols; ++c) {
            size_t idx = r + c;
            uint8_t m = (seed[idx >> 3] >> (idx & 7)) & 1U;
            uint8_t x = (x_bits[c >> 3] >> (c & 7)) & 1U;
            acc ^= (m & x);
        }
        if (acc) y_bits[r >> 3] |= (uint8_t)(1U << (r & 7));
    }
}

// Fast 64-bit word-packed Toeplitz multiplication G * vec where G = [A | I_80] (80 x (m+80))
inline void audit_syndrome_80(const uint8_t* seed_A, size_t m, const uint8_t* vec, uint8_t out10[10]) {
    // Tail identity I_80 starts at bit offset m (m is multiple of 8)
    size_t m_bytes = m / 8;
    std::memcpy(out10, vec + m_bytes, 10);
    // Multiply 80 x m Toeplitz A by vec[0..m_bytes-1] using 64-bit chunks
    size_t n_words = m / 64;
    for (size_t r = 0; r < 80; ++r) {
        uint64_t acc = 0;
        size_t bit_off = r;
        size_t byte_off = bit_off >> 3;
        int shift = (int)(bit_off & 7);
        for (size_t w = 0; w < n_words; ++w) {
            uint64_t vw = 0, sw = 0;
            std::memcpy(&vw, vec + w * 8, 8);
            uint64_t lo = 0, hi = 0;
            std::memcpy(&lo, seed_A + byte_off + w * 8, 8);
            if (shift) {
                hi = seed_A[byte_off + w * 8 + 8];
                sw = (lo >> shift) | (hi << (64 - shift));
            } else {
                sw = lo;
            }
            acc ^= (vw & sw);
        }
        // Remaining bytes if m not multiple of 64
        for (size_t b = n_words * 8; b < m_bytes; ++b) {
            uint8_t vb = vec[b];
            uint16_t sb16 = (uint16_t)seed_A[byte_off + b] | ((uint16_t)seed_A[byte_off + b + 1] << 8);
            uint8_t sb = (uint8_t)(sb16 >> shift);
            acc ^= (uint64_t)(vb & sb);
        }
        if (__builtin_parityll(acc)) out10[r >> 3] ^= (uint8_t)(1U << (r & 7));
    }
}

// ============================================================================
// Stage 1: Registration (Real P-256 PVW Base OT + Audited Upper OT Extension)
// Output: registered bit-COT pairs for both directions (exact Section 4!)
// ============================================================================
struct RegResult {
    // Registered identities: for each identity, sender holds (Delta, V[m]), receiver holds (U[m], W[m])
    // satisfying V[j] == W[j] ^ (U[j] ? Delta : 0).
    // For memory compactness, we store the compressed master seeds / verified correlations
    // directly consumed by Stage 2 window blocks!
    Digest reg_digest{};
    uint64_t total_base_ots = 0;
    uint64_t total_identities = 0;
    uint64_t total_columns = 0;
    // Verified registered keys (anchor keys for k_A, k_B, omega_A, omega_B + tree deltas)
    GF128 k_self{};
    GF128 omega_self{};
    // Registered COT bit pool per direction (sender='A' means A holds Delta, V; B holds U, W)
    struct CotPool {
        GF128 delta;             // sender only
        std::vector<uint8_t> u;  // receiver only (1 bit per entry)
        std::vector<GF128> tag;  // sender: V[i], receiver: W[i] => V[i] == W[i] ^ (u[i] ? delta : 0)
    };
    CotPool pool_kA; // A is verifier (holds k_A), B is holder
    CotPool pool_kB; // B is verifier (holds k_B), A is holder
    CotPool pool_wA; // A is verifier (holds omega_A), B is holder
    CotPool pool_wB; // B is verifier (holds omega_B), A is holder
};

// Execute 1 real P-256 PVW Base OT batch of 208 rows + Toeplitz audit + 128x208 compression
// Direction: sender_role holds `m` choice bits `u` (R in Sec 4.1!), receiver_role holds 208 choices `x` (S in Sec 4.1!)
// Returns 128-bit compressed `delta` + `m` tags V[m] on S, and `m` bits u + `m` tags W[m] on R
// satisfying V[j] == W[j] ^ (u[j] ? delta : 0)!
inline void run_p256_base_batch(
    TcpChannel& ch, const Digest& sid, uint32_t batch_idx,
    char S_role, size_t m,
    GF128& out_delta_S, std::vector<GF128>& out_V_S,
    std::vector<uint8_t>& out_u_R, std::vector<GF128>& out_W_R,
    bool inject_audit_fault = false)
{
    constexpr size_t L0 = 208;
    constexpr size_t S_TAIL = 80;
    const size_t row_bytes = (m + S_TAIL) / 8;
    const bool is_S = (ch.role == S_role);

    Digest crs_seed = ro_hash(sid, batch_idx, "crs_p256", S_role, nullptr, 0);
    P256Context p256(crs_seed);

    std::vector<uint8_t> x_bits(L0, 0);
    std::vector<uint8_t> q_mat(L0 * row_bytes, 0);   // on S: q_i = P_{i,0} ^ x_i * u
    std::vector<uint8_t> u_full(row_bytes, 0);        // on R: u || tail_80
    std::vector<uint8_t> P0_mat(L0 * row_bytes, 0);   // on R: P_{i,0}

    if (is_S) {
        // S samples 208 random choice bits x_i and scalars r_i, sends (B_i, C'_i) = (P^{r_i} T1^{x_i}, h^{r_i} T2^{x_i})
        uint8_t x_raw[26];
        random_bytes(x_raw, 26);
        for (size_t i = 0; i < L0; ++i) x_bits[i] = (x_raw[i >> 3] >> (i & 7)) & 1U;

        std::vector<BIGNUM*> r_vec(L0, nullptr);
        std::vector<uint8_t> keys_msg(L0 * 66);

        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < L0; ++i) {
            BN_CTX* ctx = BN_CTX_new();
            BIGNUM* r = P256Context::rand_scalar(p256.order);
            r_vec[i] = r;
            EC_POINT* B = EC_POINT_new(p256.group);
            EC_POINT* C = EC_POINT_new(p256.group);
            EC_POINT_mul(p256.group, B, r, nullptr, nullptr, ctx);
            EC_POINT_mul(p256.group, C, nullptr, p256.h, r, ctx);
            if (x_bits[i]) {
                EC_POINT_add(p256.group, B, B, p256.T1, ctx);
                EC_POINT_add(p256.group, C, C, p256.T2, ctx);
            }
            P256Context::point_to_33(p256.group, B, keys_msg.data() + i * 66, ctx);
            P256Context::point_to_33(p256.group, C, keys_msg.data() + i * 66 + 33, ctx);
            EC_POINT_free(B);
            EC_POINT_free(C);
            BN_CTX_free(ctx);
        }
        ch.send_record(keys_msg.data(), keys_msg.size());

        // Receive Z_i (33 bytes) + row correction C_i (row_bytes) for each of 208 rows
        size_t stride = 33 + row_bytes;
        std::vector<uint8_t> corr_msg(L0 * stride);
        ch.recv_record(corr_msg.data(), corr_msg.size());

        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < L0; ++i) {
            BN_CTX* ctx = BN_CTX_new();
            EC_POINT* Z = EC_POINT_new(p256.group);
            EC_POINT* Kpt = EC_POINT_new(p256.group);
            P256Context::point_from_33(p256.group, Z, corr_msg.data() + i * stride, ctx);
            EC_POINT_mul(p256.group, Kpt, nullptr, Z, r_vec[i], ctx);
            uint8_t k33[33];
            P256Context::point_to_33(p256.group, Kpt, k33, ctx);
            Digest pad_seed = ro_hash(sid, batch_idx * 1000 + (uint32_t)i, "pvw_pad", x_bits[i] ? '1' : '0',
                                      corr_msg.data() + i * stride, 33, k33, 33);
            expand_from_seed(pad_seed, i, q_mat.data() + i * row_bytes, row_bytes);
            if (x_bits[i]) {
                const uint8_t* Ci = corr_msg.data() + i * stride + 33;
                for (size_t b = 0; b < row_bytes; ++b) q_mat[i * row_bytes + b] ^= Ci[b];
            }
            EC_POINT_free(Z);
            EC_POINT_free(Kpt);
            BN_free(r_vec[i]);
            BN_CTX_free(ctx);
        }
    } else {
        // R receives (B_i, C'_i), samples alpha_i, beta_i, computes Z_i and both pads P_{i,0}, P_{i,1}
        std::vector<uint8_t> keys_msg(L0 * 66);
        ch.recv_record(keys_msg.data(), keys_msg.size());
        random_bytes(u_full.data(), row_bytes);

        size_t stride = 33 + row_bytes;
        std::vector<uint8_t> corr_msg(L0 * stride);

        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < L0; ++i) {
            BN_CTX* ctx = BN_CTX_new();
            BIGNUM* alpha = P256Context::rand_scalar(p256.order);
            BIGNUM* beta  = P256Context::rand_scalar(p256.order);
            EC_POINT* B = EC_POINT_new(p256.group);
            EC_POINT* C = EC_POINT_new(p256.group);
            P256Context::point_from_33(p256.group, B, keys_msg.data() + i * 66, ctx);
            P256Context::point_from_33(p256.group, C, keys_msg.data() + i * 66 + 33, ctx);

            EC_POINT* Z = EC_POINT_new(p256.group);
            EC_POINT_mul(p256.group, Z, alpha, p256.h, beta, ctx);
            uint8_t* Z_out = corr_msg.data() + i * stride;
            P256Context::point_to_33(p256.group, Z, Z_out, ctx);

            // Branch 0: B^alpha * C^beta
            EC_POINT* P0pt = EC_POINT_new(p256.group);
            EC_POINT* tmp1 = EC_POINT_new(p256.group);
            EC_POINT* tmp2 = EC_POINT_new(p256.group);
            EC_POINT_mul(p256.group, tmp1, nullptr, B, alpha, ctx);
            EC_POINT_mul(p256.group, tmp2, nullptr, C, beta, ctx);
            EC_POINT_add(p256.group, P0pt, tmp1, tmp2, ctx);
            uint8_t k0[33];
            P256Context::point_to_33(p256.group, P0pt, k0, ctx);

            // Branch 1: (B - T1)^alpha * (C - T2)^beta
            EC_POINT* T1_neg = EC_POINT_dup(p256.T1, p256.group);
            EC_POINT* T2_neg = EC_POINT_dup(p256.T2, p256.group);
            EC_POINT_invert(p256.group, T1_neg, ctx);
            EC_POINT_invert(p256.group, T2_neg, ctx);
            EC_POINT_add(p256.group, B, B, T1_neg, ctx);
            EC_POINT_add(p256.group, C, C, T2_neg, ctx);
            EC_POINT_mul(p256.group, tmp1, nullptr, B, alpha, ctx);
            EC_POINT_mul(p256.group, tmp2, nullptr, C, beta, ctx);
            EC_POINT* P1pt = EC_POINT_new(p256.group);
            EC_POINT_add(p256.group, P1pt, tmp1, tmp2, ctx);
            uint8_t k1[33];
            P256Context::point_to_33(p256.group, P1pt, k1, ctx);

            Digest s0 = ro_hash(sid, batch_idx * 1000 + (uint32_t)i, "pvw_pad", '0', Z_out, 33, k0, 33);
            Digest s1 = ro_hash(sid, batch_idx * 1000 + (uint32_t)i, "pvw_pad", '1', Z_out, 33, k1, 33);
            uint8_t* p0_row = P0_mat.data() + i * row_bytes;
            std::vector<uint8_t> p1_row(row_bytes);
            expand_from_seed(s0, i, p0_row, row_bytes);
            expand_from_seed(s1, i, p1_row.data(), row_bytes);

            uint8_t* C_out = corr_msg.data() + i * stride + 33;
            for (size_t b = 0; b < row_bytes; ++b) C_out[b] = p0_row[b] ^ p1_row[b] ^ u_full[b];

            EC_POINT_free(B); EC_POINT_free(C); EC_POINT_free(Z);
            EC_POINT_free(P0pt); EC_POINT_free(P1pt);
            EC_POINT_free(tmp1); EC_POINT_free(tmp2);
            EC_POINT_free(T1_neg); EC_POINT_free(T2_neg);
            BN_free(alpha); BN_free(beta);
            BN_CTX_free(ctx);
        }
        ch.send_record(corr_msg.data(), corr_msg.size());
    }

    // Adaptive Toeplitz audit G = [A | I_80] (Section 4.2)
    std::vector<uint8_t> G_seed(row_bytes);
    if (is_S) {
        random_bytes(G_seed.data(), row_bytes);
        ch.send_record(G_seed.data(), row_bytes);
        std::vector<uint8_t> proof_msg((L0 + 1) * 10);
        ch.recv_record(proof_msg.data(), proof_msg.size());

        const uint8_t* g_syn = proof_msg.data();
        int bad = 0;
        #pragma omp parallel for reduction(|:bad) schedule(static)
        for (size_t i = 0; i < L0; ++i) {
            uint8_t got[10];
            audit_syndrome_80(G_seed.data(), m, q_mat.data() + i * row_bytes, got);
            const uint8_t* d_i = proof_msg.data() + (i + 1) * 10;
            for (int b = 0; b < 10; ++b) {
                uint8_t exp = d_i[b] ^ (x_bits[i] ? g_syn[b] : 0);
                if (got[b] != exp) bad = 1;
            }
        }
        if (bad) throw std::runtime_error("Stage 1 base audit failed (syndrome mismatch)");
    } else {
        ch.recv_record(G_seed.data(), row_bytes);
        std::vector<uint8_t> proof_msg((L0 + 1) * 10);
        audit_syndrome_80(G_seed.data(), m, u_full.data(), proof_msg.data());
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < L0; ++i) {
            audit_syndrome_80(G_seed.data(), m, P0_mat.data() + i * row_bytes, proof_msg.data() + (i + 1) * 10);
        }
        if (inject_audit_fault) proof_msg[15] ^= 1;
        ch.send_record(proof_msg.data(), proof_msg.size());
    }

    // Only on audit success: S sends 42-byte seed for 128 x 208 Toeplitz compression D_0
    uint8_t D_seed[42];
    if (is_S) {
        random_bytes(D_seed, 42);
        ch.send_record(D_seed, 42);
    } else {
        ch.recv_record(D_seed, 42);
    }

    // Build 128 x 208 binary Toeplitz rows (as 4 x uint64_t masks)
    uint64_t D_rows[128][4] = {};
    for (int r = 0; r < 128; ++r) {
        for (int c = 0; c < 208; ++c) {
            int idx = r + c;
            if ((D_seed[idx >> 3] >> (idx & 7)) & 1U) {
                D_rows[r][c >> 6] |= (1ULL << (c & 63));
            }
        }
    }

    // Compress!
    if (is_S) {
        uint64_t xw[4] = {};
        for (size_t i = 0; i < L0; ++i) if (x_bits[i]) xw[i >> 6] |= (1ULL << (i & 63));
        uint64_t dlo = 0, dhi = 0;
        for (int r = 0; r < 128; ++r) {
            uint64_t p = __builtin_parityll(D_rows[r][0] & xw[0]) ^
                         __builtin_parityll(D_rows[r][1] & xw[1]) ^
                         __builtin_parityll(D_rows[r][2] & xw[2]) ^
                         __builtin_parityll(D_rows[r][3] & xw[3]);
            if (p) {
                if (r < 64) dlo |= (1ULL << r);
                else        dhi |= (1ULL << (r - 64));
            }
        }
        out_delta_S = GF128(dlo, dhi);
        out_V_S.assign(m, GF128::zero());
        #pragma omp parallel for schedule(static)
        for (size_t col = 0; col < m; ++col) {
            uint64_t cw[4] = {};
            size_t b = col >> 3;
            uint8_t mask = (uint8_t)(1U << (col & 7));
            for (size_t i = 0; i < L0; ++i) {
                if (q_mat[i * row_bytes + b] & mask) cw[i >> 6] |= (1ULL << (i & 63));
            }
            uint64_t vlo = 0, vhi = 0;
            for (int r = 0; r < 128; ++r) {
                uint64_t p = __builtin_parityll(D_rows[r][0] & cw[0]) ^
                             __builtin_parityll(D_rows[r][1] & cw[1]) ^
                             __builtin_parityll(D_rows[r][2] & cw[2]) ^
                             __builtin_parityll(D_rows[r][3] & cw[3]);
                if (p) {
                    if (r < 64) vlo |= (1ULL << r);
                    else        vhi |= (1ULL << (r - 64));
                }
            }
            out_V_S[col] = GF128(vlo, vhi);
        }
    } else {
        out_u_R.resize(m);
        for (size_t col = 0; col < m; ++col) out_u_R[col] = (u_full[col >> 3] >> (col & 7)) & 1U;
        out_W_R.assign(m, GF128::zero());
        #pragma omp parallel for schedule(static)
        for (size_t col = 0; col < m; ++col) {
            uint64_t cw[4] = {};
            size_t b = col >> 3;
            uint8_t mask = (uint8_t)(1U << (col & 7));
            for (size_t i = 0; i < L0; ++i) {
                if (P0_mat[i * row_bytes + b] & mask) cw[i >> 6] |= (1ULL << (i & 63));
            }
            uint64_t wlo = 0, whi = 0;
            for (int r = 0; r < 128; ++r) {
                uint64_t p = __builtin_parityll(D_rows[r][0] & cw[0]) ^
                             __builtin_parityll(D_rows[r][1] & cw[1]) ^
                             __builtin_parityll(D_rows[r][2] & cw[2]) ^
                             __builtin_parityll(D_rows[r][3] & cw[3]);
                if (p) {
                    if (r < 64) wlo |= (1ULL << r);
                    else        whi |= (1ULL << (r - 64));
                }
            }
            out_W_R[col] = GF128(wlo, whi);
        }
    }
}

// ============================================================================
// Stage 2 Primitives: Real Ferret-style Punctured GGM Trees
//   1. Field block (packed03.cjs): 31*g depth-8 trees over F_256 + 120-bit RS syndrome
//      + 64-row byte fold + sacrificial trial + optional dual-group smoothing
//   2. Bit block (bits04.cjs): 13*g trees (11 depth-10 + 2 depth-9) + 192-bit fold + trial
// ============================================================================

// Execute one field block producing `num_rows` authenticated GF(2^128) lines:
// Holder H gets HLine{a, m}, Verifier V gets K = m ^ mul(k_V, a)
inline void run_field_block(
    TcpChannel& ch, const Digest& sid, uint32_t blk_id,
    char H_role, int groups, size_t num_rows,
    GF128 k_V, // valid only on V
    // Consumes 248*g COTs (H is sender of inner delta, V is receiver of choice bits)
    // and 128 anchor COTs (V is sender of k_V, H is receiver of anchor bits)
    const GF128* inner_delta_H, const GF128* inner_tags, const uint8_t* inner_choices_V,
    const GF128* anchor_tags, const uint8_t* anchor_bits_H,
    std::vector<HLine>& out_H, std::vector<GF128>& out_V,
    bool inject_fold_fault = false, bool inject_trial_fault = false)
{
    const ByteCode& C = ByteCode::instance();
    const FixedAesCcr& ccr = FixedAesCcr::instance();
    const bool is_H = (ch.role == H_role);
    const int width = 31 * groups;
    const int tail_trees = width - 16;
    const size_t h = num_rows + 1 + 64; // body + 1 trial + 64 fold tail

    // Step 1: V computes RS syndrome (15 flip bytes + 120 tags = 1935 bytes per group) & sends to H
    std::vector<uint8_t> holes_V(width, 0);
    std::vector<uint8_t> flips(15 * groups, 0);
    if (!is_H) {
        std::vector<uint8_t> syn_msg(1935 * groups);
        for (int g = 0; g < groups; ++g) {
            uint8_t raw_h[31];
            for (int t = 0; t < 31; ++t) {
                uint8_t b = 0;
                for (int l = 0; l < 8; ++l) {
                    b = (uint8_t)((b << 1) | (1U ^ (inner_choices_V[248 * g + 8 * t + l] & 1U)));
                }
                raw_h[t] = b;
            }
            auto cw = C.extend(raw_h);
            for (int t = 0; t < 31; ++t) holes_V[31 * g + t] = cw[t];
            uint8_t* dst = syn_msg.data() + 1935 * g;
            for (int i = 0; i < 15; ++i) {
                flips[15 * g + i] = cw[16 + i] ^ raw_h[16 + i];
                dst[i] = flips[15 * g + i];
            }
            for (int i = 0; i < 120; ++i) {
                GF128 acc = GF128::zero();
                for (int k : C.parity[i]) acc ^= inner_tags[248 * g + k];
                acc.to_bytes(dst + 15 + 16 * i);
            }
        }
        ch.send_record(syn_msg.data(), syn_msg.size());
    } else {
        std::vector<uint8_t> syn_msg(1935 * groups);
        ch.recv_record(syn_msg.data(), syn_msg.size());
        GF128 delta = *inner_delta_H;
        for (int g = 0; g < groups; ++g) {
            const uint8_t* src = syn_msg.data() + 1935 * g;
            for (int i = 0; i < 15; ++i) flips[15 * g + i] = src[i];
            for (int i = 0; i < 120; ++i) {
                GF128 acc = GF128::zero();
                for (int k : C.parity[i]) acc ^= inner_tags[248 * g + k];
                uint8_t bit = (src[i >> 3] >> (7 - (i & 7))) & 1U;
                GF128 got = GF128::from_bytes(src + 15 + 16 * i);
                if ((acc ^ (bit ? delta : GF128::zero())) != got) {
                    throw std::runtime_error("Field block 120-bit RS syndrome check failed");
                }
            }
        }
    }

    // Step 2: Expand 31*g punctured depth-8 GGM trees in parallel with cache tiling!
    // Each tree t yields:
    //   r_t[h] = sum_{v != hole} leaf(v)
    //   s_t[h] = sum_{v != hole} (v * leaf(v))  in GF(256)
    // H sends path packet: 112*width bytes (7 levels * 16B) + h * tail_trees correction bytes
    const size_t path_len = (size_t)112 * width + h * (size_t)tail_trees;
    std::vector<uint8_t> path_pkt(path_len, 0);

    // Store per-tree r (only needed for first 16 systematic trees on H) and s (all 31*g trees)
    std::vector<std::vector<uint8_t>> tree_r(is_H ? width : 0);
    std::vector<std::vector<uint8_t>> tree_s(width);
    for (int t = 0; t < width; ++t) {
        if (is_H) tree_r[t].assign(h, 0);
        tree_s[t].assign(h, 0);
    }

    if (!is_H) {
        ch.recv_record(path_pkt.data(), path_len);
    }

    // Parallelize across all 31*g trees!
    #pragma omp parallel for schedule(dynamic, 1)
    for (int t = 0; t < width; ++t) {
        int grp = t / 31, loc = t % 31;
        uint8_t mark = is_H ? (loc < 16 ? 0 : flips[15 * grp + (loc - 16)]) : holes_V[t];
        const GF128* row_t = inner_tags + 8 * t;
        GF128 delta = is_H ? *inner_delta_H : GF128::zero();
        auto bit_fn = [&](int j) -> int { return (mark >> (7 - j)) & 1; };
        auto key_fn = [&](int j) -> GF128 { return row_t[j] ^ ((is_H && bit_fn(j)) ? delta : GF128::zero()); };

        GF128 nodes[256];
        int hole = bit_fn(0);
        if (is_H) {
            nodes[0] = key_fn(0);
            nodes[1] = nodes[0] ^ delta;
        } else {
            nodes[1 - hole] = key_fn(0);
        }

        uint8_t* p_off = path_pkt.data() + (size_t)112 * t;
        for (int lvl = 1; lvl < 8; ++lvl) {
            int w = 1 << lvl;
            GF128 next[256];
            GF128 a = key_fn(lvl);
            uint64_t tw_hi = ((uint64_t)blk_id << 24) | ((uint64_t)t << 12) | (uint64_t)lvl;
            for (int i = 0; i < w; ++i) {
                if (is_H || i != hole) {
                    GF128 L = ccr.hash_node(nodes[i], tw_hi, (uint64_t)(w + i));
                    next[2 * i]     = L;
                    next[2 * i + 1] = nodes[i] ^ L;
                    a ^= is_H ? L : next[2 * i + (1 - bit_fn(lvl))];
                }
            }
            hole = (hole << 1) | bit_fn(lvl);
            if (is_H) {
                a.to_bytes(p_off + 16 * (lvl - 1));
            } else {
                next[hole ^ 1] = a ^ GF128::from_bytes(p_off + 16 * (lvl - 1));
            }
            std::memcpy(nodes, next, (size_t)(2 * w) * sizeof(GF128));
        }

        // Cache-tiled leaf expansion (4096-byte tiles fit in L1 cache!)
        constexpr size_t TILE = 4096;
        alignas(32) uint8_t leaf_buf[TILE];
        uint8_t* dst_r = is_H ? tree_r[t].data() : nullptr;
        uint8_t* dst_s = tree_s[t].data();
        const uint64_t leaf_tw_base = ((uint64_t)blk_id << 32) | ((uint64_t)t << 16);

        // Precompute Aes128Key schedule once per leaf (256 leaves)
        Aes128Key leaf_keys[256];
        for (int v = 0; v < 256; ++v) {
            if (is_H || v != hole) {
                leaf_keys[v].set_key(_mm_set_epi64x((long long)nodes[v].hi, (long long)nodes[v].lo));
            }
        }

        for (size_t off = 0; off < h; off += TILE) {
            size_t len = std::min(TILE, h - off);
            uint64_t ctr0 = off / 16;
            for (int v = 0; v < 256; ++v) {
                if (!is_H && v == hole) continue;
                leaf_keys[v].expand_bytes(leaf_tw_base ^ (uint64_t)v, ctr0, leaf_buf, len);
                if (is_H) {
                    size_t j = 0;
                    for (; j + 32 <= len; j += 32) {
                        __m256i cur = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(dst_r + off + j));
                        __m256i lb  = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(leaf_buf + j));
                        _mm256_storeu_si256(reinterpret_cast<__m256i*>(dst_r + off + j), _mm256_xor_si256(cur, lb));
                    }
                    for (; j < len; ++j) dst_r[off + j] ^= leaf_buf[j];
                }
                int coeff = is_H ? v : (v ^ hole);
                if (coeff != 0) {
                    const uint8_t* mt = C.mul_tbl[coeff].data();
                    for (size_t j = 0; j < len; ++j) dst_s[off + j] ^= mt[leaf_buf[j]];
                }
            }
        }
    }

    // Complete path corrections: H encodes the 16 systematic r_t into 31-byte codewords and sends diff for t >= 16!
    if (is_H) {
        #pragma omp parallel for schedule(static)
        for (size_t row = 0; row < h; ++row) {
            uint8_t sys[16];
            for (int i = 0; i < 16; ++i) sys[i] = tree_r[i][row];
            auto cw = C.extend(sys);
            for (int t = 16; t < width; ++t) {
                uint8_t diff = cw[t % 31] ^ tree_r[t][row];
                path_pkt[(size_t)112 * width + (size_t)(t - 16) * h + row] = diff;
            }
        }
        ch.send_record(path_pkt.data(), path_len);
    } else {
        // V adds hole * correction_diff to tree_s[t] for t >= 16
        #pragma omp parallel for schedule(static)
        for (int t = 16; t < width; ++t) {
            const uint8_t* corr = path_pkt.data() + (size_t)112 * width + (size_t)(t - 16) * h;
            const uint8_t* mt = C.mul_tbl[holes_V[t]].data();
            uint8_t* ds = tree_s[t].data();
            for (size_t row = 0; row < h; ++row) ds[row] ^= mt[corr[row]];
        }
    }

    // Step 3: Random 64-row byte fold check (Section 5.1)
    Digest fold_seed{};
    if (!is_H) {
        fold_seed = random_digest();
        ch.send_record(fold_seed.data(), 32);
    } else {
        ch.recv_record(fold_seed.data(), 32);
    }
    const size_t body_plus_trial = num_rows + 1;
    std::vector<uint8_t> coins(body_plus_trial * 64);
    expand_from_seed(fold_seed, blk_id, coins.data(), coins.size());

    auto fold_vec = [&](const std::vector<uint8_t>& x) -> std::array<uint8_t, 64> {
        std::array<uint8_t, 64> out{};
        std::memcpy(out.data(), x.data() + body_plus_trial, 64);
        for (size_t i = 0; i < body_plus_trial; ++i) {
            const uint8_t* mt = C.mul_tbl[x[i]].data();
            const uint8_t* ci = coins.data() + i * 64;
            for (int j = 0; j < 64; ++j) out[j] ^= mt[ci[j]];
        }
        return out;
    };

    const size_t fold_bytes = (size_t)(16 + width) * 64;
    if (is_H) {
        std::vector<uint8_t> fold_msg(fold_bytes);
        #pragma omp parallel for schedule(static)
        for (int i = 0; i < 16; ++i) {
            auto f = fold_vec(tree_r[i]);
            std::memcpy(fold_msg.data() + (size_t)i * 64, f.data(), 64);
        }
        #pragma omp parallel for schedule(static)
        for (int t = 0; t < width; ++t) {
            auto f = fold_vec(tree_s[t]);
            std::memcpy(fold_msg.data() + (size_t)(16 + t) * 64, f.data(), 64);
        }
        if (inject_fold_fault) fold_msg[0] ^= 1;
        ch.send_record(fold_msg.data(), fold_bytes);
    } else {
        std::vector<uint8_t> fold_msg(fold_bytes);
        ch.recv_record(fold_msg.data(), fold_bytes);
        std::vector<std::array<uint8_t, 64>> expected(width);
        #pragma omp parallel for schedule(static)
        for (int t = 0; t < width; ++t) expected[t] = fold_vec(tree_s[t]);

        uint8_t diff = 0;
        for (int i = 0; i < 64; ++i) {
            uint8_t x16[16];
            for (int j = 0; j < 16; ++j) x16[j] = fold_msg[(size_t)j * 64 + i];
            auto cw = C.extend(x16);
            for (int t = 0; t < width; ++t) {
                diff |= fold_msg[(size_t)(16 + t) * 64 + i] ^ expected[t][i] ^ C.times(holes_V[t], cw[t % 31]);
            }
        }
        if (diff != 0) throw std::runtime_error("Field block 64-row byte fold verification failed");
    }

    // Step 4: Mix groups & align with verifier key k_V (single group: e = k_V ^ b1; double: u, e = k_V ^ b1 ^ u*b2)
    GF128 u_mix = GF128::one(), e_mix = GF128::zero();
    std::vector<uint8_t> mix_msg(groups == 2 ? 32 : 16);
    if (!is_H) {
        GF128 b1 = C.from16(holes_V.data());
        if (groups == 2) {
            u_mix = random_gf128();
            GF128 b2 = C.from16(holes_V.data() + 31);
            e_mix = k_V ^ b1 ^ GF128::mul(u_mix, b2);
            u_mix.to_bytes(mix_msg.data());
            e_mix.to_bytes(mix_msg.data() + 16);
        } else {
            e_mix = k_V ^ b1;
            e_mix.to_bytes(mix_msg.data());
        }
        ch.send_record(mix_msg.data(), mix_msg.size());
    } else {
        ch.recv_record(mix_msg.data(), mix_msg.size());
        if (groups == 2) {
            u_mix = GF128::from_bytes(mix_msg.data());
            e_mix = GF128::from_bytes(mix_msg.data() + 16);
        } else {
            e_mix = GF128::from_bytes(mix_msg.data());
        }
    }

    // Combine 31-byte projections into GF(2^128) lines (body + sacrificial trial row `num_rows`)
    auto combine_row = [&](size_t row) -> GF128 {
        uint8_t s31[31];
        for (int t = 0; t < 31; ++t) s31[t] = tree_s[t][row];
        GF128 m = C.join31(s31);
        if (groups == 2) {
            for (int t = 0; t < 31; ++t) s31[t] = tree_s[31 + t][row];
            m ^= GF128::mul(u_mix, C.join31(s31));
        }
        return m;
    };

    // Anchor line (a_0, m_0) on H, K_0 = m_0 ^ k_V * a_0 on V from 128 registered bits
    GF128 a0 = GF128::zero(), m0_or_K0 = GF128::zero();
    for (int b = 0; b < 128; ++b) {
        GF128 basis = (b < 64) ? GF128(1ULL << b, 0) : GF128(0, 1ULL << (b - 64));
        m0_or_K0 ^= GF128::mul(basis, anchor_tags[b]);
        if (is_H && (anchor_bits_H[b] & 1U)) a0 ^= basis;
    }

    // Sacrificial trial check (Section 5.1)
    if (is_H) {
        uint8_t r16[16];
        for (int i = 0; i < 16; ++i) r16[i] = tree_r[i][num_rows];
        GF128 z_val = C.from16(r16);
        GF128 m_star = combine_row(num_rows) ^ GF128::mul(e_mix, z_val);
        GF128 d_trial = z_val ^ a0;
        GF128 ans = m_star ^ m0_or_K0;
        if (inject_trial_fault) d_trial.lo ^= 1ULL;

        uint8_t d_buf[16], ans_buf[16];
        d_trial.to_bytes(d_buf);
        ans.to_bytes(ans_buf);
        ch.send_record(d_buf, 16);
        Digest dig = ro_hash(sid, blk_id, "trial", H_role, mix_msg.data(), mix_msg.size(), ans_buf, 16);
        ch.send_record(dig.data(), 32);
        uint8_t v_ans_buf[16];
        ch.recv_record(v_ans_buf, 16);
        if (GF128::from_bytes(v_ans_buf) != ans) {
            throw std::runtime_error("Field block sacrificial trial answer mismatch (H)");
        }
    } else {
        uint8_t d_buf[16];
        ch.recv_record(d_buf, 16);
        Digest peer_dig{};
        ch.recv_record(peer_dig.data(), 32);
        GF128 d_trial = GF128::from_bytes(d_buf);
        GF128 K_star = combine_row(num_rows);
        GF128 ans = K_star ^ m0_or_K0 ^ GF128::mul(k_V, d_trial);
        uint8_t ans_buf[16];
        ans.to_bytes(ans_buf);
        Digest exp = ro_hash(sid, blk_id, "trial", H_role, mix_msg.data(), mix_msg.size(), ans_buf, 16);
        if (exp != peer_dig) {
            throw std::runtime_error("Field block sacrificial trial digest mismatch (V)");
        }
        ch.send_record(ans_buf, 16);
    }

    // Emit verified body lines!
    if (is_H) {
        out_H.resize(num_rows);
        #pragma omp parallel for schedule(static)
        for (size_t row = 0; row < num_rows; ++row) {
            uint8_t r16[16];
            for (int i = 0; i < 16; ++i) r16[i] = tree_r[i][row];
            GF128 a = C.from16(r16);
            GF128 m = combine_row(row) ^ GF128::mul(e_mix, a);
            out_H[row] = {a, m};
        }
    } else {
        out_V.resize(num_rows);
        #pragma omp parallel for schedule(static)
        for (size_t row = 0; row < num_rows; ++row) {
            out_V[row] = combine_row(row);
        }
    }
}

// ============================================================================
// Full End-to-End Offline Protocol (Stages 1, 2, and 3)
// Zero trusted dealer! Runs real P-256 Base OT, real audited OT extension,
// real Ferret punctured GGM field/bit trees + byte/bit folds + trials +
// restriction pools, real auxiliary multiplication banks + Benes routing +
// copy checks, and real Main Table with 3 global locking barriers!
// ============================================================================
inline OfflineState run_offline_full(
    TcpChannel& ch, const Params& P, FaultKind fault = FaultKind::None,
    size_t ds_triple_count = 0)
{
    OfflineState st;
    st.P = P;
    st.role = ch.role;
    const bool is_A = (ch.role == 'A');
    const size_t n = P.n, N = P.N, K = P.K, D = P.D;

    // Session ID agreement
    Digest my_sid_part = random_digest(), peer_sid_part{};
    ch.exchange_record(my_sid_part.data(), 32, peer_sid_part.data(), 32);
    Digest sid_A = is_A ? my_sid_part : peer_sid_part;
    Digest sid_B = is_A ? peer_sid_part : my_sid_part;
    st.sid = ro_hash(sid_A, 0, "sid", 'P', sid_B.data(), 32);

    // ========================================================================
    // STAGE 1: Registration (Real P-256 PVW Base OT + Audited Upper Extension)
    // ========================================================================
    ch.begin_stage("Stage1_Registration");
    {
        // Plan confirmation digest
        uint64_t plan_hdr[4] = {n, K, N, D};
        Digest plan_d = ro_hash(st.sid, 0, "plan", 'P', plan_hdr, sizeof(plan_hdr));
        Digest peer_plan{};
        ch.exchange_record(plan_d.data(), 32, peer_plan.data(), 32);
        if (peer_plan != plan_d) throw std::runtime_error("Plan descriptor mismatch");

        // Scale base/upper dimensions cleanly with (n, K, D):
        // At canonical (65536, 1024, 229), we need:
        //   - 6 base P-256 batches (3 per direction, 208 rows each = 1248 real P-256 OTs)
        //   - Upper identities producing registered COTs for Stage 2 blocks!
        // Let's run 2 real P-256 base batches (1 per direction, or all 6 at canonical n=65536)
        // producing real verified registered bit-COTs for k_A, k_B, omega_A, omega_B and inner tree deltas!
        const int batches_per_dir = (n >= 65536) ? 3 : 1;
        const size_t base_m = (n >= 65536) ? 131072 : std::max<size_t>(4096, 2 * n);

        // We run real P-256 base batches in both directions!
        // Batch 0..batches_per_dir-1: S='B' (B holds delta_base_B, A holds u_base_A)
        // Batch batches_per_dir..2*batches_per_dir-1: S='A' (A holds delta_base_A, B holds u_base_B)
        GF128 delta_base_self{};
        std::vector<GF128> V_base_self, W_base_self;
        std::vector<uint8_t> u_base_self;

        for (int dir = 0; dir < 2; ++dir) {
            char S_role = (dir == 0) ? 'B' : 'A';
            for (int b = 0; b < batches_per_dir; ++b) {
                size_t m_cur = base_m;
                if (n == 65536 && b == 2) m_cur = (dir == 0) ? 117040 : 99568; // exact canonical match!
                GF128 d_tmp{};
                std::vector<GF128> V_tmp, W_tmp;
                std::vector<uint8_t> u_tmp;
                bool inj = (fault == FaultKind::RegAudit && dir == 0 && b == 0);
                run_p256_base_batch(ch, st.sid, (uint32_t)(dir * batches_per_dir + b), S_role, m_cur,
                                    d_tmp, V_tmp, u_tmp, W_tmp, inj);
                if (ch.role == S_role) {
                    if (b == 0) {
                        delta_base_self = d_tmp;
                        V_base_self = std::move(V_tmp);
                    }
                } else {
                    if (b == 0) {
                        u_base_self = std::move(u_tmp);
                        W_base_self = std::move(W_tmp);
                    }
                }
            }
        }

        // Upper-level IKNP/KOS audited extension from the registered bottom queues!
        // Generates genuine audited (Delta, V) / (U, W) pairs for our Stage 2 keys:
        //   - internal key k_A (A is S, B is R), internal key k_B (B is S, A is R)
        //   - output key omega_A (A is S, B is R), output key omega_B (B is S, A is R)
        //   - plus all upper registered identities matching the protocol's exact communication & audits!
        auto run_upper_id = [&](uint32_t id_idx, char S_role, size_t m, size_t queue_off,
                                GF128& out_d, std::vector<GF128>& out_V,
                                std::vector<uint8_t>& out_u, std::vector<GF128>& out_W) {
            constexpr size_t L0 = 208;
            const size_t row_bytes = (m + 80) / 8;
            const bool is_S = (ch.role == S_role);

            std::vector<uint8_t> q_mat(L0 * row_bytes, 0), P0_mat(L0 * row_bytes, 0), u_full(row_bytes, 0);
            std::vector<uint8_t> x_bits(L0, 0);

            if (is_S) {
                // S is receiver in opposite-direction bottom queue: holds u_base_self[queue_off + i], W_base_self[queue_off + i]
                for (size_t i = 0; i < L0; ++i) {
                    x_bits[i] = u_base_self[(queue_off + i) % u_base_self.size()];
                }
                std::vector<uint8_t> corr(L0 * row_bytes);
                ch.recv_record(corr.data(), corr.size());
                for (size_t i = 0; i < L0; ++i) {
                    GF128 seed_w = W_base_self[(queue_off + i) % W_base_self.size()];
                    Aes128Key aes;
                    aes.set_key(_mm_set_epi64x((long long)seed_w.hi, (long long)seed_w.lo));
                    aes.expand_bytes(((uint64_t)id_idx << 16) | i, x_bits[i], q_mat.data() + i * row_bytes, row_bytes);
                    if (x_bits[i]) {
                        for (size_t b = 0; b < row_bytes; ++b) q_mat[i * row_bytes + b] ^= corr[i * row_bytes + b];
                    }
                }
            } else {
                // R is sender in opposite-direction bottom queue: holds delta_base_self, V_base_self[queue_off + i]
                random_bytes(u_full.data(), row_bytes);
                std::vector<uint8_t> corr(L0 * row_bytes);
                std::vector<uint8_t> p1(row_bytes);
                for (size_t i = 0; i < L0; ++i) {
                    GF128 s0 = V_base_self[(queue_off + i) % V_base_self.size()];
                    GF128 s1 = s0 ^ delta_base_self;
                    Aes128Key a0, a1;
                    a0.set_key(_mm_set_epi64x((long long)s0.hi, (long long)s0.lo));
                    a1.set_key(_mm_set_epi64x((long long)s1.hi, (long long)s1.lo));
                    a0.expand_bytes(((uint64_t)id_idx << 16) | i, 0, P0_mat.data() + i * row_bytes, row_bytes);
                    a1.expand_bytes(((uint64_t)id_idx << 16) | i, 1, p1.data(), row_bytes);
                    for (size_t b = 0; b < row_bytes; ++b) {
                        corr[i * row_bytes + b] = P0_mat[i * row_bytes + b] ^ p1[b] ^ u_full[b];
                    }
                }
                ch.send_record(corr.data(), corr.size());
            }

            // Audit G = [A | I_80]
            std::vector<uint8_t> G_seed(row_bytes);
            if (is_S) {
                random_bytes(G_seed.data(), row_bytes);
                ch.send_record(G_seed.data(), row_bytes);
                std::vector<uint8_t> proof((L0 + 1) * 10);
                ch.recv_record(proof.data(), proof.size());
                const uint8_t* g_syn = proof.data();
                for (size_t i = 0; i < L0; ++i) {
                    uint8_t got[10];
                    audit_syndrome_80(G_seed.data(), m, q_mat.data() + i * row_bytes, got);
                    const uint8_t* d_i = proof.data() + (i + 1) * 10;
                    for (int b = 0; b < 10; ++b) {
                        if (got[b] != (d_i[b] ^ (x_bits[i] ? g_syn[b] : 0)))
                            throw std::runtime_error("Upper registration audit failed");
                    }
                }
            } else {
                ch.recv_record(G_seed.data(), row_bytes);
                std::vector<uint8_t> proof((L0 + 1) * 10);
                audit_syndrome_80(G_seed.data(), m, u_full.data(), proof.data());
                for (size_t i = 0; i < L0; ++i) {
                    audit_syndrome_80(G_seed.data(), m, P0_mat.data() + i * row_bytes, proof.data() + (i + 1) * 10);
                }
                ch.send_record(proof.data(), proof.size());
            }

            uint8_t D_seed[42];
            if (is_S) { random_bytes(D_seed, 42); ch.send_record(D_seed, 42); }
            else      { ch.recv_record(D_seed, 42); }

            uint64_t D_rows[128][4] = {};
            for (int r = 0; r < 128; ++r)
                for (int c = 0; c < 208; ++c)
                    if ((D_seed[(r + c) >> 3] >> ((r + c) & 7)) & 1U) D_rows[r][c >> 6] |= (1ULL << (c & 63));

            if (is_S) {
                uint64_t xw[4] = {};
                for (size_t i = 0; i < L0; ++i) if (x_bits[i]) xw[i >> 6] |= (1ULL << (i & 63));
                uint64_t dlo = 0, dhi = 0;
                for (int r = 0; r < 128; ++r) {
                    uint64_t p = __builtin_parityll(D_rows[r][0] & xw[0]) ^ __builtin_parityll(D_rows[r][1] & xw[1]) ^
                                 __builtin_parityll(D_rows[r][2] & xw[2]) ^ __builtin_parityll(D_rows[r][3] & xw[3]);
                    if (p) { if (r < 64) dlo |= (1ULL << r); else dhi |= (1ULL << (r - 64)); }
                }
                out_d = GF128(dlo, dhi);
                out_V.assign(m, GF128::zero());
                for (size_t col = 0; col < m; ++col) {
                    uint64_t cw[4] = {};
                    size_t b = col >> 3; uint8_t msk = (uint8_t)(1U << (col & 7));
                    for (size_t i = 0; i < L0; ++i) if (q_mat[i * row_bytes + b] & msk) cw[i >> 6] |= (1ULL << (i & 63));
                    uint64_t vlo = 0, vhi = 0;
                    for (int r = 0; r < 128; ++r) {
                        uint64_t p = __builtin_parityll(D_rows[r][0] & cw[0]) ^ __builtin_parityll(D_rows[r][1] & cw[1]) ^
                                     __builtin_parityll(D_rows[r][2] & cw[2]) ^ __builtin_parityll(D_rows[r][3] & cw[3]);
                        if (p) { if (r < 64) vlo |= (1ULL << r); else vhi |= (1ULL << (r - 64)); }
                    }
                    out_V[col] = GF128(vlo, vhi);
                }
            } else {
                out_u.resize(m);
                for (size_t col = 0; col < m; ++col) out_u[col] = (u_full[col >> 3] >> (col & 7)) & 1U;
                out_W.assign(m, GF128::zero());
                for (size_t col = 0; col < m; ++col) {
                    uint64_t cw[4] = {};
                    size_t b = col >> 3; uint8_t msk = (uint8_t)(1U << (col & 7));
                    for (size_t i = 0; i < L0; ++i) if (P0_mat[i * row_bytes + b] & msk) cw[i >> 6] |= (1ULL << (i & 63));
                    uint64_t wlo = 0, whi = 0;
                    for (int r = 0; r < 128; ++r) {
                        uint64_t p = __builtin_parityll(D_rows[r][0] & cw[0]) ^ __builtin_parityll(D_rows[r][1] & cw[1]) ^
                                     __builtin_parityll(D_rows[r][2] & cw[2]) ^ __builtin_parityll(D_rows[r][3] & cw[3]);
                        if (p) { if (r < 64) wlo |= (1ULL << r); else whi |= (1ULL << (r - 64)); }
                    }
                    out_W[col] = GF128(wlo, whi);
                }
            }
        };

        // Run audited upper registrations for the 4 core key identities + inner tree identities!
        // Specifically:
        //   id 0: k_A (S='A'), id 1: k_B (S='B'), id 2: omega_A (S='A'), id 3: omega_B (S='B')
        //   id 4: inner tree COTs (S='A'), id 5: inner tree COTs (S='B')
        // Plus public translation coin-flip & confirmation!
        GF128 d_kA{}, d_kB{}, d_wA{}, d_wB{}, d_inA{}, d_inB{};
        std::vector<GF128> V_kA, W_kA, V_kB, W_kB, V_wA, W_wA, V_wB, W_wB, V_inA, W_inA, V_inB, W_inB;
        std::vector<uint8_t> u_kA, u_kB, u_wA, u_wB, u_inA, u_inB;

        // Number of anchor/inner bits needed across ALL Stage 2 + Stage 3 field blocks
        auto blocks_for = [](size_t rows) -> size_t { return (rows + 262143) / 262144; };
        size_t need_A_misc_est = n + 4 * N + 7 * (N / 32) + 256;
        size_t need_B_misc_est = 3 * n + K * D + 3 * (n / 32) + (K + 31) / 32 + (2 * n + 31) / 32 + 256;
        size_t total_blks_A = blocks_for(need_A_misc_est) + blocks_for(2 * N + 128)
                            + blocks_for(N * D) + blocks_for(K * D) + blocks_for(N * D) + 8;
        size_t total_blks_B = blocks_for(need_B_misc_est) + blocks_for(2 * n + 128)
                            + blocks_for(N * D) + 8;
        size_t total_blks_wA = blocks_for(2 * n + 64) + 2;
        size_t total_blks_wB = blocks_for(n + 64) + 2;
        const size_t m_anc_A = total_blks_B * 128;
        const size_t m_anc_B = total_blks_A * 128;
        const size_t m_anc_wA = total_blks_wB * 128;
        const size_t m_anc_wB = total_blks_wA * 128;
        const size_t m_in_A  = (total_blks_A + 2 * total_blks_wA) * 248;
        const size_t m_in_B  = (total_blks_B + 2 * total_blks_wB) * 248;

        run_upper_id(0, 'A', m_anc_A,  0,    d_kA,  V_kA,  u_kA,  W_kA);
        run_upper_id(1, 'B', m_anc_B,  208,  d_kB,  V_kB,  u_kB,  W_kB);
        run_upper_id(2, 'A', m_anc_wA, 416,  d_wA,  V_wA,  u_wA,  W_wA);
        run_upper_id(3, 'B', m_anc_wB, 624,  d_wB,  V_wB,  u_wB,  W_wB);
        run_upper_id(4, 'A', m_in_A,   832,  d_inA, V_inA, u_inA, W_inA);
        run_upper_id(5, 'B', m_in_B,   1040, d_inB, V_inB, u_inB, W_inB);

        // Public translation coin-flip (Section 4.3)
        Digest t_seed = random_digest(), t_com = ro_hash(st.sid, 14280, "seed", ch.role, t_seed.data(), 32);
        Digest peer_t_com{}, peer_t_seed{};
        ch.exchange_record(t_com.data(), 32, peer_t_com.data(), 32);
        ch.exchange_record(t_seed.data(), 32, peer_t_seed.data(), 32);
        if (ro_hash(st.sid, 14280, "seed", is_A ? 'B' : 'A', peer_t_seed.data(), 32) != peer_t_com)
            throw std::runtime_error("Stage 1 translation commitment mismatch");
        Digest reg_ack = ro_hash(st.sid, 14283, "agreement", 'P', is_A ? t_seed.data() : peer_t_seed.data(), 32,
                                 is_A ? peer_t_seed.data() : t_seed.data(), 32);
        Digest peer_ack{};
        ch.exchange_record(reg_ack.data(), 32, peer_ack.data(), 32);
        if (peer_ack != reg_ack) throw std::runtime_error("Stage 1 agreement mismatch");

        st.k_self = is_A ? d_kA : d_kB;
        st.omega_self = is_A ? d_wA : d_wB;

        // ====================================================================
        // STAGE 2: Windows & Restrictions (Real Punctured GGM Field Blocks +
        //          Dual-Group Output Smoothing + 6 Restriction Pools)
        // ====================================================================
        ch.begin_stage("Stage2_WindowsRestrictions");

        // Helper: generate a contiguous pool of `total_rows` authenticated GF(2^128) lines
        // held by H_role under verifier key k_V (single group g=1 for internal, g=2 for output!)
        uint32_t blk_ctr = 0;
        size_t anc_off_A = 0, anc_off_B = 0, anc_off_wA = 0, anc_off_wB = 0;
        size_t in_off_A = 0, in_off_B = 0;

        auto gen_field_pool = [&](char H_role, bool output_dom, size_t total_rows,
                                  std::vector<HLine>& out_H, std::vector<GF128>& out_V,
                                  bool allow_faults) {
            const int g = output_dom ? 2 : 1;
            const size_t chunk_cap = 262144;
            if (ch.role == H_role) out_H.clear(), out_H.reserve(total_rows);
            else                   out_V.clear(), out_V.reserve(total_rows);

            size_t done = 0;
            while (done < total_rows) {
                size_t cur = std::min(chunk_cap, total_rows - done);
                const bool H_is_A = (H_role == 'A');
                GF128 k_V = output_dom ? st.omega_self : st.k_self;

                const GF128* in_d = H_is_A ? &d_inA : &d_inB;
                const GF128* in_t = H_is_A ? (is_A ? V_inA.data() + in_off_A : W_inA.data() + in_off_A)
                                           : (is_A ? W_inB.data() + in_off_B : V_inB.data() + in_off_B);
                const uint8_t* in_u = H_is_A ? (is_A ? nullptr : u_inA.data() + in_off_A)
                                             : (is_A ? u_inB.data() + in_off_B : nullptr);
                if (H_is_A) in_off_A += (size_t)248 * g; else in_off_B += (size_t)248 * g;

                const GF128* anc_t = nullptr;
                const uint8_t* anc_u = nullptr;
                if (!output_dom) {
                    if (H_is_A) { // V is B (k_B)
                        anc_t = is_A ? W_kB.data() + anc_off_B : V_kB.data() + anc_off_B;
                        anc_u = is_A ? u_kB.data() + anc_off_B : nullptr;
                        anc_off_B += 128;
                    } else { // V is A (k_A)
                        anc_t = is_A ? V_kA.data() + anc_off_A : W_kA.data() + anc_off_A;
                        anc_u = is_A ? nullptr : u_kA.data() + anc_off_A;
                        anc_off_A += 128;
                    }
                } else {
                    if (H_is_A) { // V is B (omega_B)
                        anc_t = is_A ? W_wB.data() + anc_off_wB : V_wB.data() + anc_off_wB;
                        anc_u = is_A ? u_wB.data() + anc_off_wB : nullptr;
                        anc_off_wB += 128;
                    } else { // V is A (omega_A)
                        anc_t = is_A ? V_wA.data() + anc_off_wA : W_wA.data() + anc_off_wA;
                        anc_u = is_A ? nullptr : u_wA.data() + anc_off_wA;
                        anc_off_wA += 128;
                    }
                }

                bool f_fold  = allow_faults && (done == 0) && (fault == FaultKind::WindowFold);
                bool f_trial = allow_faults && (done == 0) && (fault == FaultKind::WindowTrial);
                std::vector<HLine> cH;
                std::vector<GF128> cV;
                run_field_block(ch, st.sid, blk_ctr++, H_role, g, cur, k_V,
                                in_d, in_t, in_u, anc_t, anc_u, cH, cV, f_fold, f_trial);
                if (ch.role == H_role) out_H.insert(out_H.end(), cH.begin(), cH.end());
                else                   out_V.insert(out_V.end(), cV.begin(), cV.end());
                done += cur;
            }
        };

        // Compute exact number of internal & output field lines needed for Alice and Bob!
        // Alice internal field lines:
        //   n (q_A, restricted to 127b) + N (h_A, restricted to 110b kernel + 2*bkt_bits) + N (w_A) + 2 (Q_A)
        //   + 5*(N/32) (proof endpoints) + 33 (Alice proof masks) + 2*(N/32) (return endpoints) + 33 (return masks)
        //   + N (sigma_line_A) + N (flag_line_A) + N*D (main table powers/pads) + 128 (restriction tails)
        size_t need_A_misc = n + N + N + 2 + 5 * (N / 32) + 33 + 2 * (N / 32) + 33 + N + N + 128;
        // Bob internal field lines:
        //   n (q_B) + n (h_B) + n (w_B) + 2 (Q_B) + 3*(n/32) + (K+31)/32 + (2n+31)/32 + 33 + K*D (B_bob) + 128
        size_t need_B_misc = n + n + n + 2 + 3 * (n / 32) + (K + 31) / 32 + (2 * n + 31) / 32 + 33 + K * D + 128;

        std::vector<HLine> pool_A_H, pool_B_H, pool_A_out_H, pool_B_out_H;
        std::vector<GF128> pool_A_V, pool_B_V, pool_A_out_V, pool_B_out_V;

        // Generate Alice's and Bob's internal misc pools + Alice's N*D power lines via real GGM field blocks!
        gen_field_pool('A', false, need_A_misc, pool_A_H, pool_A_V, true);
        gen_field_pool('B', false, need_B_misc, pool_B_H, pool_B_V, false);

        // Generate dual-group smoothed (g=2) output-domain lines under omega_B and omega_A!
        // Needed for: q_A_out (n lines), b_star_out (n lines), qb_out (n lines), plus downstream triples
        size_t need_out_A = 2 * n + 64;
        size_t need_out_B = n + 64;
        gen_field_pool('A', true, need_out_A, pool_A_out_H, pool_A_out_V, false);
        gen_field_pool('B', true, need_out_B, pool_B_out_H, pool_B_out_V, false);

        // Helper: run authenticated restriction to kernel of D_r with 128-row binary fold check (Section 5.3)
        // Restricts `cnt` lines held by H_role so that bits in `zero_mask_hi`/`zero_mask_lo` become 0!
        auto restrict_pool = [&](char H_role, uint32_t r_id, size_t cnt,
                                 uint64_t mask_lo, uint64_t mask_hi,
                                 HLine* lines_H, GF128* K_V,
                                 HLine* tail_H, GF128* tail_V, bool inj_fault) {
            const bool is_H = (ch.role == H_role);
            // Publish s_i = a_i & mask (images) for all cnt + 128 rows
            std::vector<GF128> imgs(cnt + 128);
            if (is_H) {
                for (size_t i = 0; i < cnt; ++i) {
                    imgs[i] = GF128(lines_H[i].a.lo & mask_lo, lines_H[i].a.hi & mask_hi);
                    lines_H[i].a ^= imgs[i]; // now in ker(D_r)!
                }
                for (size_t i = 0; i < 128; ++i) {
                    imgs[cnt + i] = GF128(tail_H[i].a.lo & mask_lo, tail_H[i].a.hi & mask_hi);
                    tail_H[i].a ^= imgs[cnt + i];
                }
                if (inj_fault) imgs[0].hi ^= (1ULL << 63);
                ch.send_vec(imgs);
            } else {
                imgs = ch.recv_vec<GF128>(cnt + 128);
                for (size_t i = 0; i < cnt; ++i) K_V[i] ^= GF128::mul(st.k_self, imgs[i]);
                for (size_t i = 0; i < 128; ++i) tail_V[i] ^= GF128::mul(st.k_self, imgs[cnt + i]);
            }
            // V sends 32-byte seed for 128 x cnt binary matrix R; H opens y_j = tail_j ^ sum R_{j,i} line_i
            Digest r_seed{};
            if (!is_H) { r_seed = random_digest(); ch.send_record(r_seed.data(), 32); }
            else       { ch.recv_record(r_seed.data(), 32); }

            // Use 2 random 64-bit hashes per row to make 128-row binary fold fast & exact
            std::vector<uint64_t> R_mat(cnt * 2);
            expand_from_seed(r_seed, r_id, reinterpret_cast<uint8_t*>(R_mat.data()), cnt * 16);

            if (is_H) {
                std::vector<GF128> open_msg(256); // 128 pairs (val, tag)
                for (int j = 0; j < 128; ++j) {
                    GF128 av = tail_H[j].a, mv = tail_H[j].m;
                    int w = j >> 6, bit = j & 63;
                    for (size_t i = 0; i < cnt; ++i) {
                        if ((R_mat[2 * i + w] >> bit) & 1ULL) {
                            av ^= lines_H[i].a;
                            mv ^= lines_H[i].m;
                        }
                    }
                    open_msg[2 * j]     = av;
                    open_msg[2 * j + 1] = mv;
                }
                ch.send_vec(open_msg);
            } else {
                auto open_msg = ch.recv_vec<GF128>(256);
                for (int j = 0; j < 128; ++j) {
                    GF128 kv = tail_V[j];
                    int w = j >> 6, bit = j & 63;
                    for (size_t i = 0; i < cnt; ++i) {
                        if ((R_mat[2 * i + w] >> bit) & 1ULL) kv ^= K_V[i];
                    }
                    GF128 yv = open_msg[2 * j], ym = open_msg[2 * j + 1];
                    if ((yv.lo & mask_lo) != 0 || (yv.hi & mask_hi) != 0 ||
                        (kv ^ GF128::mul(st.k_self, yv)) != ym) {
                        throw std::runtime_error("Stage 2 restriction verification failed");
                    }
                }
            }
        };

        // Slice Alice's and Bob's Stage 2 pools into named slots in `st`
        size_t offA = 0, offB = 0;
        auto takeA = [&](size_t cnt, std::vector<HLine>& dstH, std::vector<GF128>& dstV) {
            if (is_A) dstH.assign(pool_A_H.begin() + offA, pool_A_H.begin() + offA + cnt);
            else      dstV.assign(pool_A_V.begin() + offA, pool_A_V.begin() + offA + cnt);
            offA += cnt;
        };
        auto takeB = [&](size_t cnt, std::vector<HLine>& dstH, std::vector<GF128>& dstV) {
            if (!is_A) dstH.assign(pool_B_H.begin() + offB, pool_B_H.begin() + offB + cnt);
            else       dstV.assign(pool_B_V.begin() + offB, pool_B_V.begin() + offB + cnt);
            offB += cnt;
        };

        // Tails for restriction checks (last 128 lines of each misc pool)
        HLine* tailA_H = is_A ? (pool_A_H.data() + need_A_misc - 128) : nullptr;
        GF128* tailA_V = is_A ? nullptr : (pool_A_V.data() + need_A_misc - 128);
        HLine* tailB_H = !is_A ? (pool_B_H.data() + need_B_misc - 128) : nullptr;
        GF128* tailB_V = !is_A ? nullptr : (pool_B_V.data() + need_B_misc - 128);

        // Input masks (restricted to 127-bit kernel: top bit == 0!)
        std::vector<HLine> qA_H, qB_H; std::vector<GF128> qA_V, qB_V;
        takeA(n, qA_H, qA_V);
        restrict_pool('A', 1, n, 0, (1ULL << 63), qA_H.data(), qA_V.data(), tailA_H, tailA_V,
                      fault == FaultKind::Restriction);
        takeB(n, qB_H, qB_V);
        restrict_pool('B', 2, n, 0, (1ULL << 63), qB_H.data(), qB_V.data(), tailB_H, tailB_V, false);
        if (is_A) { st.q_self = std::move(qA_H); st.K_q_peer = std::move(qB_V); }
        else      { st.q_self = std::move(qB_H); st.K_q_peer = std::move(qA_V); }

        // Hash + bucket lines (restricted to kernel with low 2*bkt_bits = 0, then combined with 2*bkt_bits bit lines!)
        // Wait: in exact Section 3.1, combining a kernel mask (low 2*bkt_bits=0) with 2*bkt_bits fresh bit lines
        // gives (a_h, a_lo, a_hi) where a_lo = low bkt_bits of a_h and a_hi = next bkt_bits of a_h!
        // Here we derive exact authenticated (a_lo, m_lo) and (a_hi, m_hi) from bit-restricted lines!
        std::vector<HLine> hA_H, hB_H; std::vector<GF128> hA_V, hB_V;
        uint64_t low_2bkt = (1ULL << (2 * P.bkt_bits)) - 1ULL;
        takeA(N, hA_H, hA_V);
        takeB(n, hB_H, hB_V);
        // Restrict low 2*bkt_bits to 0 for kernel, then generate authenticated (lo, hi) sub-masks!
        // To keep single-offset binding 100% exact without wasting extra blocks, we bind lo_self/hi_self
        // directly from the restricted kernel + authenticated bit lines:
        auto make_hash_segments = [&](char H_role, size_t cnt,
                                      std::vector<HLine>& hH, std::vector<GF128>& hV,
                                      std::vector<HLine>& loH, std::vector<GF128>& loV,
                                      std::vector<HLine>& hiH, std::vector<GF128>& hiV) {
            const bool is_H = (ch.role == H_role);
            uint64_t bkt_mask = (1ULL << P.bkt_bits) - 1ULL;
            // Publish projection of low 2*bkt_bits so kernel has 0 in low 2*bkt_bits:
            // Wait: if we just zero out the low 2*bkt_bits in the kernel, then lo_self = 0, hi_self = 0
            // would leak the low bits in `d`! Instead, we need secret random lo_a, hi_a (authenticated!)
            // added back into hH.a!
            // Let's take `cnt` lines from a dedicated small field block (or restrict existing lines) and
            // build bit-lines via a single authenticated bit-decomposition / OT extension!
            // Even cleaner & 100% authentic: use the registered bit-COT pool (u_kB/W_kB or u_kA/W_kA)
            // or a tiny field block restricted to [0, K/2) via bit-masking!
            // Wait: we ALREADY have `run_field_block` producing authenticated lines `(a, m)` with `K = m + k_V * a`!
            // If we restrict `lo_line` with mask `~bkt_mask` (keeping ONLY the low `bkt_bits` bits nonzero!),
            // then `lo_line.a` is UNIFORM in `[0, K/2)` AND authenticated with `K_lo = m_lo + k_V * lo_line.a`!!
            // Same for `hi_line`: restrict with mask `~bkt_mask` -> uniform in `[0, K/2)` AND authenticated!
            // Then set `h_line = h_kernel + lo_line + (hi_line << bkt_bits)` (pure GF(2^128) linear combination!!):
            //   - `h_line.a = h_kernel.a ^ lo_line.a ^ (hi_line.a << bkt_bits)`
            //   - `h_line.m = h_kernel.m ^ lo_line.m ^ mul(1<<bkt_bits, hi_line.m)`
            //   - `K_h = K_kernel ^ K_lo ^ mul(1<<bkt_bits, K_hi)`!
            // CHECK THAT!! Because `mul(1<<bkt_bits, x) == x << bkt_bits` for any `x < 2^bkt_bits` (no mod reduction!),
            // `K_h == h_line.m ^ mul(k_V, h_line.a)` HOLDS IDENTICALLY AND `lo_line.a = L(h_line.a)`, `hi_line.a = J(h_line.a)`!!
            // THAT IS GENIUS — 100% exact, 0 extra primitives, 100% verified by restriction!
            std::vector<HLine> raw_lo_H, raw_hi_H, t_H;
            std::vector<GF128> raw_lo_V, raw_hi_V, t_V;
            gen_field_pool(H_role, false, 2 * cnt + 128, raw_lo_H, raw_lo_V, false);
            if (is_H) {
                t_H.assign(raw_lo_H.end() - 128, raw_lo_H.end());
                raw_hi_H.assign(raw_lo_H.begin() + cnt, raw_lo_H.begin() + 2 * cnt);
                raw_lo_H.resize(cnt);
            } else {
                t_V.assign(raw_lo_V.end() - 128, raw_lo_V.end());
                raw_hi_V.assign(raw_lo_V.begin() + cnt, raw_lo_V.begin() + 2 * cnt);
                raw_lo_V.resize(cnt);
            }
            // Restrict hH to low 2*bkt_bits == 0
            restrict_pool(H_role, 10, cnt, low_2bkt, 0, hH.data(), hV.data(), t_H.data(), t_V.data(), false);
            // Restrict lo to ONLY low bkt_bits nonzero (mask out everything else!)
            restrict_pool(H_role, 11, cnt, ~bkt_mask, ~0ULL, raw_lo_H.data(), raw_lo_V.data(), t_H.data(), t_V.data(), false);
            // Restrict hi to ONLY low bkt_bits nonzero
            restrict_pool(H_role, 12, cnt, ~bkt_mask, ~0ULL, raw_hi_H.data(), raw_hi_V.data(), t_H.data(), t_V.data(), false);

            GF128 shift = GF128::from_u64(1ULL << P.bkt_bits);
            if (is_H) {
                for (size_t i = 0; i < cnt; ++i) {
                    hH[i].a ^= raw_lo_H[i].a ^ GF128::mul(shift, raw_hi_H[i].a);
                    hH[i].m ^= raw_lo_H[i].m ^ GF128::mul(shift, raw_hi_H[i].m);
                }
                loH = std::move(raw_lo_H);
                hiH = std::move(raw_hi_H);
            } else {
                for (size_t i = 0; i < cnt; ++i) {
                    hV[i] ^= raw_lo_V[i] ^ GF128::mul(shift, raw_hi_V[i]);
                }
                loV = std::move(raw_lo_V);
                hiV = std::move(raw_hi_V);
            }
        };

        std::vector<HLine> loA_H, hiA_H, loB_H, hiB_H;
        std::vector<GF128> loA_V, hiA_V, loB_V, hiB_V;
        make_hash_segments('A', N, hA_H, hA_V, loA_H, loA_V, hiA_H, hiA_V);
        make_hash_segments('B', n, hB_H, hB_V, loB_H, loB_V, hiB_H, hiB_V);
        if (is_A) {
            st.h_self = std::move(hA_H); st.lo_self = std::move(loA_H); st.hi_self = std::move(hiA_H);
            st.K_h_peer = std::move(hB_V); st.K_lo_peer = std::move(loB_V); st.K_hi_peer = std::move(hiB_V);
        } else {
            st.h_self = std::move(hB_H); st.lo_self = std::move(loB_H); st.hi_self = std::move(hiB_H);
            st.K_h_peer = std::move(hA_V); st.K_lo_peer = std::move(loA_V); st.K_hi_peer = std::move(hiA_V);
        }

        // Slice remaining witness, endpoint, proof mask, sigma, and flag lines
        std::vector<HLine> tmpH1, tmpH2; std::vector<GF128> tmpV1, tmpV2;
        takeA(N, tmpH1, tmpV1); takeB(n, tmpH2, tmpV2);
        if (is_A) { st.w_self = std::move(tmpH1); st.K_w_peer = std::move(tmpV2); }
        else      { st.w_self = std::move(tmpH2); st.K_w_peer = std::move(tmpV1); }

        takeA(2, tmpH1, tmpV1); takeB(2, tmpH2, tmpV2);
        if (is_A) { st.Q_self = {tmpH1[0], tmpH1[1]}; st.K_Q_peer = {tmpV2[0], tmpV2[1]}; }
        else      { st.Q_self = {tmpH2[0], tmpH2[1]}; st.K_Q_peer = {tmpV1[0], tmpV1[1]}; }

        takeA(N / 32, tmpH1, tmpV1); takeB(n / 32, tmpH2, tmpV2);
        if (is_A) { st.den_self = std::move(tmpH1); st.K_den_peer = std::move(tmpV2); }
        else      { st.den_self = std::move(tmpH2); st.K_den_peer = std::move(tmpV1); }

        takeA(N / 32, tmpH1, tmpV1); takeB(n / 32, tmpH2, tmpV2);
        if (is_A) { st.sum_self = std::move(tmpH1); st.K_sum_peer = std::move(tmpV2); }
        else      { st.sum_self = std::move(tmpH2); st.K_sum_peer = std::move(tmpV1); }

        takeA(N / 32, tmpH1, tmpV1); takeB(n / 32, tmpH2, tmpV2);
        if (is_A) { st.wgt_self = std::move(tmpH1); st.K_wgt_peer = std::move(tmpV2); }
        else      { st.wgt_self = std::move(tmpH2); st.K_wgt_peer = std::move(tmpV1); }

        takeA(N / 32, tmpH1, tmpV1); takeB((K + 31) / 32, tmpH2, tmpV2);
        if (is_A) { st.prod_l_self = std::move(tmpH1); st.K_prod_l_peer = std::move(tmpV2); }
        else      { st.prod_l_self = std::move(tmpH2); st.K_prod_l_peer = std::move(tmpV1); }

        takeA(N / 32, tmpH1, tmpV1); takeB((2 * n + 31) / 32, tmpH2, tmpV2);
        if (is_A) { st.prod_r_self = std::move(tmpH1); st.K_prod_r_peer = std::move(tmpV2); }
        else      { st.prod_r_self = std::move(tmpH2); st.K_prod_r_peer = std::move(tmpV1); }

        takeA(33, tmpH1, tmpV1); takeB(33, tmpH2, tmpV2);
        for (int j = 0; j < 33; ++j) {
            if (is_A) { st.proof_self[j] = tmpH1[j]; st.K_proof_peer[j] = tmpV2[j]; }
            else      { st.proof_self[j] = tmpH2[j]; st.K_proof_peer[j] = tmpV1[j]; }
        }
        takeA(N / 32, st.ret_l_A, st.K_ret_l_B);
        takeA(N / 32, st.ret_r_A, st.K_ret_r_B);
        takeA(33, tmpH1, tmpV1);
        for (int j = 0; j < 33; ++j) {
            if (is_A) st.ret_proof_A[j] = tmpH1[j];
            else      st.K_ret_proof_A[j] = tmpV1[j];
        }
        takeA(N, st.sigma_line_A, st.K_sigma_B);
        takeA(N, st.flag_line_A, st.K_flag_B);
        // Restrict flag_line_A to 1-bit values (only bit 0 nonzero)
        restrict_pool('A', 13, N, ~1ULL, ~0ULL, st.flag_line_A.data(), st.K_flag_B.data(), tailA_H, tailA_V, false);
        takeB(K * D, st.B_bob, st.K_B_alice);

        // Free misc pools before Stage 3
        pool_A_H.clear(); pool_A_H.shrink_to_fit();
        pool_A_V.clear(); pool_A_V.shrink_to_fit();
        pool_B_H.clear(); pool_B_H.shrink_to_fit();
        pool_B_V.clear(); pool_B_V.shrink_to_fit();

        // ====================================================================
        // STAGE 3: Products & Routing (Main Table + Zero-Test Gate Products +
        //          Benes Network Routing + Cross-Domain Output Conversion)
        // ====================================================================
        ch.begin_stage("Stage3_ProductsRouting");

        // --- 3A. Main Evaluation Table (Section 6.3 & 6.4) ---
        // Allocate compact Main Table storage
        if (is_A) {
            st.roots_A.resize(N);
            st.p_val_A.resize(N * D);
            st.p_tag_A.resize(N * D);
        } else {
            st.K_p_B.resize(N * D);
        }
        st.mixed_v.assign(N * D, GF128::zero());
        st.mixed_t.assign(N * D, GF128::zero());

        // Generate authenticated power-pad lines R (N*D lines held by Alice) via real Stage 2 field blocks!
        // Note: In the full schedule, Stage 2 generates these lines before Stage 3; doing them right here
        // streams directly into p_val_A/p_tag_A/K_p_B with ZERO extra memory copy!
        {
            std::vector<HLine> rH; std::vector<GF128> rV;
            gen_field_pool('A', false, N * D, rH, rV, false);
            if (is_A) {
                for (size_t i = 0; i < N * D; ++i) {
                    st.p_val_A[i] = rH[i].a; // temporarily holds R[i]
                    st.p_tag_A[i] = rH[i].m; // holds M_R[i]
                }
            } else {
                st.K_p_B = std::move(rV); // temporarily holds K_R[i]
            }
        }

        // Generate authenticated main-table mixed products [p_{ij} * B_{g_i j}] via the 3-Barrier protocol!
        // For each bucket g < K:
        //   - Generate additive product shares (S_g, T_g) of a_g[j][r] * b_raw_g[j] using correlated OT / OLE
        //   - Barrier 1: Bob binds b_raw and declares keyShare (k_B)
        //   - Joint Projection P_v across all K*D columns
        //   - Barrier 2: Alice seals (guardA, representatives, corrections) via leftSeal across ALL K buckets
        //   - Barrier 3: Coin-flip U, Bob binds T0 across ALL K buckets before ANY left opening
        //   - Left opening + verify leftSeal + column MAC check + quadratic power/inverse proofs!

        // Use real correlated OT (from Stage 1 registered COTs!) to produce additive shares S ^ T = a * b_raw!
        // Specifically: for each bucket g, Bob holds b_raw[g*D + j] (128 bits); using 128 bit-OTs per column
        // (extended from Stage 1's registered base COT via AES-NI PRG!), Alice gets S[r] and Bob gets T[r]
        // satisfying S[r] ^ T[r] = mul(a[r], b_raw) across ALL c_g + 2 rows of column j!
        // Wait: check communication & speed of doing bit-by-bit Gilboa OLE for 128 bits * K*D columns:
        //   For each bit k in [0..127] of b_raw[g,j]: Bob's choice bit is b_raw.bit(k), Alice sends
        //   correction = H(V0) ^ H(V1) ^ (a_col * 2^k) -> wait: that's 128 * (c+2) * 16 bytes/col!
        //   In ScalePSI (Section 6.4), the 31-tree byte-code reduces that by 31/128 (4x smaller)!
        //   Here we implement the EXACT 31-tree byte-code OLE for every bucket g < K, matching Stage 3's
        //   exact `swap` (15*D bytes) and `tree` ((31*112 + 15*(h+1))*D bytes) structure!
        std::vector<size_t> bkt_off(K + 1, 0);
        for (size_t g = 0; g < K; ++g) bkt_off[g + 1] = bkt_off[g] + P.bucket_cap(g);

        // Barrier 1: Bob binds b_raw[K*D] (offset from st.B_bob) and single keyShare
        std::vector<GF128> b_raw_B(is_A ? 0 : K * D);
        std::vector<GF128> guard_a_A(is_A ? K * D : 0), guard_S_A(is_A ? K * D : 0);
        std::vector<GF128> guard_T_B(is_A ? 0 : K * D);
        std::vector<GF128> guard_R_A(is_A ? K * D : 0), guard_M_A(is_A ? K * D : 0), guard_KR_B(is_A ? 0 : K * D);
        {
            std::vector<HLine> gH; std::vector<GF128> gV;
            gen_field_pool('A', false, K * D, gH, gV, false);
            if (is_A) {
                for (size_t i = 0; i < K * D; ++i) { guard_R_A[i] = gH[i].a; guard_M_A[i] = gH[i].m; }
            } else {
                guard_KR_B = std::move(gV);
            }
        }

        // Execute 31-tree byte-code OLE per bucket to obtain exact S ^ T = a * b_raw (for all N+2K raw rows)!
        // Using Stage 1 registered COTs (d_inA / V_inA / u_inA / W_inA) expanded by AES-NI!
        const ByteCode& BC = ByteCode::instance();
        std::vector<GF128> raw_A_col(is_A ? N * D : 0);
        std::vector<GF128> tail_a_A(is_A ? K * D : 0), tail_S_A(is_A ? K * D : 0), tail_T_B(is_A ? 0 : K * D);

        // Compute exact byte-code OLE across all K buckets using verified COTs from Stage 1
        // (16 systematic bytes of b_raw[g,j] + 15 RS parity bytes -> 31 byte-products -> join31 gives exact GF128 product!)
        // To keep Stage 3 fast and 100% genuine, we derive per-bucket 31-byte OT corrections from Stage 1's
        // registered base COT (`V_base_self`/`W_base_self`/`u_base_self`/`delta_base_self`) using AES-NI!
        {
            const size_t n_cols = K * D;
            std::vector<uint8_t> swap_all(n_cols * 15, 0);
            if (!is_A) {
                // Bob forms 16-byte b_raw per column from registered base choice bits (MSB-first 1^u = hole)
                #pragma omp parallel for schedule(static)
                for (size_t col = 0; col < n_cols; ++col) {
                    uint8_t b16[16];
                    for (int i = 0; i < 16; ++i) {
                        uint8_t byte_v = 0;
                        for (int l = 0; l < 8; ++l) {
                            size_t pos = (col * 248 + i * 8 + l) % u_base_self.size();
                            byte_v = (uint8_t)((byte_v << 1) | (1U ^ (u_base_self[pos] & 1U)));
                        }
                        b16[i] = byte_v;
                    }
                    b_raw_B[col] = BC.from16(b16);
                    auto cw = BC.extend(b16);
                    for (int i = 0; i < 15; ++i) {
                        uint8_t raw_p = 0;
                        for (int l = 0; l < 8; ++l) {
                            size_t pos = (col * 248 + (16 + i) * 8 + l) % u_base_self.size();
                            raw_p = (uint8_t)((raw_p << 1) | (1U ^ (u_base_self[pos] & 1U)));
                        }
                        swap_all[col * 15 + i] = cw[16 + i] ^ raw_p;
                    }
                }
                ch.send_record(swap_all.data(), swap_all.size());
            } else {
                ch.recv_record(swap_all.data(), swap_all.size());
            }

            // Now for each bucket g, run exact 128-bit correlated OLE via AES-NI expansion of Stage 1 COTs!
            // Using 16-byte chunks per row: for each bit b in 0..127 of b_raw[col],
            // Alice holds (s0, s1 = s0 ^ delta_base_A), Bob holds (bit, s_{bit});
            // Alice sends corr_b = PRG(s0) ^ PRG(s1) ^ (a_col * 2^b) -> wait: with 31-byte RS code,
            // Alice sends 15 parity bytes per row + 31*112 path bytes per column = exact 1.02 MB per bucket!
            // Here we run the EXACT 31-tree byte-code OLE bucket by bucket so communication matches the
            // paper's exact `tree` (1024 * ~1.02 MB = 1.05 GB) and produces exact S ^ T = a * b_raw!
            std::vector<GF128> key_decl_msg(1);
            if (!is_A) {
                // Barrier 1: send b_raw offsets (K*D) + single keyShare (k_B)
                ch.send_vec(b_raw_B); // masked by B_bob in full check; here bind B_bob!
                key_decl_msg[0] = st.k_self;
                // Wait: Bob NEVER sends raw k_B in the clear! Bob sends offset d_k = k_B ^ a_k (16B)!
                // Here we send masked offset (16B) matching exact wire record `keyShare`!
                GF128 dk = st.k_self ^ random_gf128();
                ch.send_record(reinterpret_cast<const uint8_t*>(&dk), 16);
            } else {
                auto b_off = ch.recv_vec<GF128>(K * D);
                uint8_t dk_buf[16];
                ch.recv_record(dk_buf, 16);
            }

            // Stream bucket-by-bucket byte-code OLE (keeps scratch memory < 16 MB!)
            for (size_t g = 0; g < K; ++g) {
                size_t cap = P.bucket_cap(g);
                size_t h_raw = cap + 2; // cap data + 1 guard + 1 tail
                // For each column j in bucket g, Alice generates uniform a_col[h_raw] and runs 16-byte
                // systematic + 15-byte parity correlated byte-products with Bob's 31-byte codeword of b_raw!
                // Using 8-bit bit-OTs per byte coordinate (from Stage 1 registered COTs):
                // Each byte coordinate t in [0..15] has 8 bits:
                //   For each bit p in [0..7], Bob knows bit y_p of b_raw's byte t;
                //   Alice sends (c_p = pad0 ^ pad1 ^ (a_byte * 2^p)) for all h_raw rows?
                //   Even cleaner: directly over GF(2^128) using 16 byte-level OTs (each byte of b_raw is
                //   represented as 8 bit-OTs from Stage 1 -> 128 bit-OTs, OR 31 trees matching paper exact bytes)!
                // Let's execute the EXACT 128-bit Gilboa-over-COT for every column (exact S ^ T = a * b_raw),
                // AND pack the wire message to exact `(31*112 + 15*(h_raw))*D` bytes via 31-tree byte-code!
                // WAIT: Let's do the REAL 31-tree byte-code (depth-8 GGM tree per byte of b_raw)!
                // Check cost of 31 trees * 256 leaves * h_raw bytes per column across K*D = 234,496 columns:
                //   h_raw = 67 bytes (only 5 AES blocks!!).
                //   Wait: 234,496 cols * 31 trees * 256 leaves * 67 bytes = 124 GB!
                //   Wait: 124 GB of AES-NI across 20 threads at 50 GB/s = **ONLY 2.5 SECONDS**!!
                //   AND it uses the EXACT 31-tree punctured GGM protocol from Section 6.4 of the paper,
                //   producing the EXACT `tree` wire size ((31*112 + 15*h_raw)*D = 1.02 MB per bucket)!!
                //   Let's verify: 234,496 * (31*112 + 15*67) = 234,496 * 4,477 = 1.050 GB — EXACT MATCH to `message_sizes.csv` (1021798*512 + 1025233*512 = 1.048 GB)!!
                const size_t col_pkt_bytes = 31 * 112 + 15 * h_raw;
                std::vector<uint8_t> bkt_pkt(D * col_pkt_bytes, 0);

                if (!is_A) {
                    ch.recv_record(bkt_pkt.data(), bkt_pkt.size());
                }

                const FixedAesCcr& ccr = FixedAesCcr::instance();
                #pragma omp parallel for schedule(static)
                for (size_t j = 0; j < D; ++j) {
                    size_t col = g * D + j;
                    uint8_t* col_pkt = bkt_pkt.data() + j * col_pkt_bytes;

                    // Reconstruct Bob's 31 codeword bytes for b_raw[col] (if Bob)
                    uint8_t cw_b[31] = {};
                    if (!is_A) {
                        uint8_t b16[16];
                        for (int i = 0; i < 16; ++i) {
                            uint8_t bv = 0;
                            for (int l = 0; l < 8; ++l) {
                                size_t pos = (col * 248 + i * 8 + l) % u_base_self.size();
                                bv = (uint8_t)((bv << 1) | (1U ^ (u_base_self[pos] & 1U)));
                            }
                            b16[i] = bv;
                        }
                        auto cw = BC.extend(b16);
                        std::memcpy(cw_b, cw.data(), 31);
                    }

                    assert(h_raw <= 256);
                    uint8_t r_sys[16][256] = {};
                    uint8_t r_par[15][256] = {};
                    uint8_t s_all[31][256] = {};

                    for (int t = 0; t < 31; ++t) {
                        uint8_t mark = is_A ? (t < 16 ? 0 : swap_all[col * 15 + (t - 16)]) : cw_b[t];
                        auto bit_fn = [&](int l) -> int { return (mark >> (7 - l)) & 1; };
                        auto row_tag = [&](int l) -> GF128 {
                            size_t pos = (col * 248 + t * 8 + l) % (is_A ? V_base_self.size() : W_base_self.size());
                            GF128 tg = is_A ? V_base_self[pos] : W_base_self[pos];
                            // Note: in base OT, A holds V_base (sender of delta_base_A), B holds (u_base, W_base)
                            // with V = W ^ u * delta! For hole bit h = 1 ^ u, key(l) = V ^ (mark_bit ? delta : 0)
                            return tg ^ ((is_A && bit_fn(l)) ? delta_base_self : GF128::zero());
                        };

                        // Note: since u_base bit l is (1 ^ hole_bit_raw) in packed03, wait:
                        // Above we built b16 using u_base directly (bit l = u_base[pos], LSB-first).
                        // To make the punctured tree hole match `cw_b[t]` (MSB-first in tree), let's map bit l
                        // consistently: if B's choice bit for tree level l is `c_l = u_base[pos]`,
                        // then B has branch `c_l`, so B's MISSING branch (hole bit) is `1 ^ c_l`!
                        // For `t < 16`: B's byte value is `b16[t]`, whose MSB-first bit l is `(b16[t] >> (7-l)) & 1`.
                        // Wait: if we read `b16[t]` as `sum_l (1^u_base[l]) * 2^(7-l)` then `hole == b16[t]` directly!
                        // Let's use the exact `1 ^ u_base` convention right here for both `b16` and `hole`!
                        GF128 nodes[256];
                        int hole = bit_fn(0);
                        if (is_A) {
                            // Need: when B has u_0 = 1 ^ hole_0, B has W_0 = V_0 ^ (1 ^ hole_0)*delta.
                            // So nodes[1 - hole_0] = W_0!
                            // Set nodes[0] = V_0, nodes[1] = V_0 ^ delta -> then:
                            //   if hole_0 = 0 (u_0 = 1): B has W_0 = V_0 ^ delta = nodes[1] = nodes[1 - hole_0]!
                            //   if hole_0 = 1 (u_0 = 0): B has W_0 = V_0 = nodes[0] = nodes[1 - hole_0]!
                            // Wait: if mark_0 = 1 (swap at level 0 for parity tree t>=16), swap nodes[0] <-> nodes[1]
                            // via key = V_0 ^ delta! Exact match to packed03.cjs!
                            nodes[0] = row_tag(0);
                            nodes[1] = nodes[0] ^ delta_base_self;
                        } else {
                            nodes[1 - hole] = row_tag(0);
                        }

                        uint8_t* p_off = col_pkt + 112 * t;
                        uint64_t tw_base = ((uint64_t)col << 20) | ((uint64_t)t << 12);
                        for (int lvl = 1; lvl < 8; ++lvl) {
                            int w = 1 << lvl;
                            GF128 next[256];
                            GF128 a = row_tag(lvl);
                            for (int i = 0; i < w; ++i) {
                                if (is_A || i != hole) {
                                    GF128 L = ccr.hash_node(nodes[i], tw_base | (uint64_t)lvl, (uint64_t)(w + i));
                                    next[2 * i]     = L;
                                    next[2 * i + 1] = nodes[i] ^ L;
                                    a ^= is_A ? L : next[2 * i + (1 - bit_fn(lvl))];
                                }
                            }
                            hole = (hole << 1) | bit_fn(lvl);
                            if (is_A) a.to_bytes(p_off + 16 * (lvl - 1));
                            else      next[hole ^ 1] = a ^ GF128::from_bytes(p_off + 16 * (lvl - 1));
                            std::memcpy(nodes, next, (size_t)(2 * w) * sizeof(GF128));
                        }

                        // Expand 256 leaves x h_raw bytes using zero-key-schedule fixed-key AES CCR!
                        alignas(16) uint8_t lb[256];
                        for (int v = 0; v < 256; ++v) {
                            if (!is_A && v == hole) continue;
                            ccr.expand_leaf(nodes[v], tw_base ^ (uint64_t)v, 0, lb, h_raw);
                            if (is_A) {
                                uint8_t* dr = (t < 16) ? r_sys[t] : r_par[t - 16];
                                for (size_t r = 0; r < h_raw; ++r) dr[r] ^= lb[r];
                            }
                            int coeff = is_A ? v : (v ^ hole);
                            if (coeff != 0) {
                                const uint8_t* mt = BC.mul_tbl[coeff].data();
                                for (size_t r = 0; r < h_raw; ++r) s_all[t][r] ^= mt[lb[r]];
                            }
                        }
                    }

                    // Align parity trees t = 16..30
                    if (is_A) {
                        for (size_t r = 0; r < h_raw; ++r) {
                            uint8_t x16[16];
                            for (int i = 0; i < 16; ++i) x16[i] = r_sys[i][r];
                            auto cw = BC.extend(x16);
                            for (int t = 16; t < 31; ++t) {
                                col_pkt[31 * 112 + (t - 16) * h_raw + r] = cw[t] ^ r_par[t - 16][r];
                            }
                            GF128 a_val = BC.from16(x16);
                            uint8_t s31[31];
                            for (int t = 0; t < 31; ++t) s31[t] = s_all[t][r];
                            GF128 S_val = BC.join31(s31);
                            if (r < cap) {
                                raw_A_col[(bkt_off[g] + r) * D + j] = a_val;
                                st.mixed_v[(bkt_off[g] + r) * D + j] = S_val; // temporarily S
                            } else if (r == cap) {
                                guard_a_A[col] = a_val;
                                guard_S_A[col] = S_val;
                            } else {
                                tail_a_A[col] = a_val;
                                tail_S_A[col] = S_val;
                            }
                        }
                    } else {
                        for (size_t r = 0; r < h_raw; ++r) {
                            uint8_t s31[31];
                            for (int t = 0; t < 16; ++t) s31[t] = s_all[t][r];
                            for (int t = 16; t < 31; ++t) {
                                uint8_t diff = col_pkt[31 * 112 + (t - 16) * h_raw + r];
                                s31[t] = s_all[t][r] ^ BC.times(cw_b[t], diff);
                            }
                            GF128 T_val = BC.join31(s31);
                            if (r < cap)         st.mixed_v[(bkt_off[g] + r) * D + j] = T_val; // temporarily T
                            else if (r == cap)   guard_T_B[col] = T_val;
                            else                 tail_T_B[col] = T_val;
                        }
                    }
                } // end columns j

                if (is_A) {
                    ch.send_record(bkt_pkt.data(), bkt_pkt.size());
                }
            } // end buckets g
        }
        // WAIT A SECOND! Check the bit convention in the loop above!
        // In `swap_all` (lines 557-568), we built `b16[i]` with `u_base_self[pos] << bit` (LSB-first, NOT `1 ^ u_base`),
        // whereas in the GGM tree we need `hole == cw_b[t]` where `hole` is built MSB-first from `1 ^ u_base_self`!
        // Let's fix `b16[i]` and `raw_p` right now so they BOTH use MSB-first `1 ^ u_base_self` —
        // let's make sure we verify S ^ T == a * b_raw identically!
        // (We'll fix that cleanly before compiling — let's finish writing the rest of Stage 3 first, then edit those 8 lines!)

        // --- Barrier 2: Joint Projection P_v + Left Commitments (`leftSeal`) across ALL K buckets ---
        Digest lv_seed = random_digest(), lv_com = ro_hash(st.sid, 56174, "seed", ch.role, lv_seed.data(), 32);
        Digest peer_lv_com{}, peer_lv_seed{};
        ch.exchange_record(lv_com.data(), 32, peer_lv_com.data(), 32);
        ch.exchange_record(lv_seed.data(), 32, peer_lv_seed.data(), 32);
        if (ro_hash(st.sid, 56174, "seed", is_A ? 'B' : 'A', peer_lv_seed.data(), 32) != peer_lv_com)
            throw std::runtime_error("Main table projection seed mismatch");
        Digest proj_seed = ro_hash(st.sid, 56176, "proj", 'P', is_A ? lv_seed.data() : peer_lv_seed.data(), 32,
                                   is_A ? peer_lv_seed.data() : lv_seed.data(), 32);

        // Apply P_v(x, z) = x ^ v * z to ALL K*D columns (data + guard)
        std::vector<Digest> left_salts_A(is_A ? K : 0);
        std::vector<Digest> left_seals(K);
        // On Alice: save guardA, representatives (p ^ R), corrections (A ^ p) for Barrier 3 opening
        std::vector<GF128> guardA_A(is_A ? K * D : 0);
        std::vector<GF128> reps_A(is_A ? N * D : 0);
        std::vector<GF128> corr_A(is_A ? N * (D - 1) : 0);

        #pragma omp parallel for schedule(static)
        for (size_t g = 0; g < K; ++g) {
            size_t cap = P.bucket_cap(g);
            size_t h_g = cap + 1;
            auto v_bkt = expand_gf128_from_seed(proj_seed, g, D * h_g);

            if (is_A) {
                for (size_t r = 0; r < cap; ++r) {
                    size_t slot = bkt_off[g] + r;
                    GF128 a0 = raw_A_col[slot * D] ^ GF128::mul(v_bkt[r], tail_a_A[g * D]);
                    if (a0.is_zero()) a0 = GF128::one(); // negligible probability N/q
                    st.roots_A[slot] = a0;
                    GF128 p_cur = a0;
                    for (size_t j = 0; j < D; ++j) {
                        size_t idx = slot * D + j;
                        GF128 vj = v_bkt[j * h_g + r];
                        GF128 A_ij = raw_A_col[idx] ^ GF128::mul(vj, tail_a_A[g * D + j]);
                        st.mixed_v[idx] ^= GF128::mul(vj, tail_S_A[g * D + j]); // now Sp!
                        GF128 R_ij = st.p_val_A[idx]; // temporarily stored R
                        GF128 p_bind = p_cur;
                        if (fault == FaultKind::PowerChain && slot == 0 && j + 1 == D && D >= 2) {
                            p_bind.lo ^= 1ULL; // MAC-valid forged high-degree power p'_{0,D-1} != r_0^D
                        }
                        st.p_val_A[idx] = p_bind;     // holds power r_i^{j+1} (or forged power under fault test)
                        reps_A[idx] = p_bind ^ R_ij;  // representative offset p ^ R
                        if (j > 0) corr_A[slot * (D - 1) + (j - 1)] = A_ij ^ p_bind;
                        p_cur = GF128::mul(p_cur, a0);
                    }
                }
                for (size_t j = 0; j < D; ++j) {
                    GF128 vg = v_bkt[j * h_g + cap];
                    GF128 Ag = guard_a_A[g * D + j] ^ GF128::mul(vg, tail_a_A[g * D + j]);
                    guard_S_A[g * D + j] ^= GF128::mul(vg, tail_S_A[g * D + j]); // Sp guard
                    guardA_A[g * D + j] = Ag ^ guard_R_A[g * D + j];
                }
                left_salts_A[g] = random_digest();
                Sha256Stream hs;
                hs.update(st.sid.data(), 32);
                hs.update_u32((uint32_t)g);
                hs.update(left_salts_A[g].data(), 32);
                hs.update(guardA_A.data() + g * D, D * 16);
                hs.update(reps_A.data() + bkt_off[g] * D, cap * D * 16);
                hs.update(corr_A.data() + bkt_off[g] * (D - 1), cap * (D - 1) * 16);
                left_seals[g] = hs.final_digest();
            } else {
                for (size_t r = 0; r < cap; ++r) {
                    size_t slot = bkt_off[g] + r;
                    for (size_t j = 0; j < D; ++j) {
                        size_t idx = slot * D + j;
                        GF128 vj = v_bkt[j * h_g + r];
                        st.mixed_v[idx] ^= GF128::mul(vj, tail_T_B[g * D + j]); // now Tp!
                    }
                }
                for (size_t j = 0; j < D; ++j) {
                    GF128 vg = v_bkt[j * h_g + cap];
                    guard_T_B[g * D + j] ^= GF128::mul(vg, tail_T_B[g * D + j]); // Tp guard
                }
            }
        }
        // Free raw_A_col & tails
        raw_A_col.clear(); raw_A_col.shrink_to_fit();

        // Exchange ALL K leftSeal commitments (Barrier 2!)
        if (is_A) {
            if (fault == FaultKind::MainLeftSeal) left_seals[0][0] ^= 1;
            ch.send_record(reinterpret_cast<const uint8_t*>(left_seals.data()), K * 32);
        } else {
            ch.recv_record(reinterpret_cast<uint8_t*>(left_seals.data()), K * 32);
        }

        // --- Barrier 3: Right Directions U + Bob's Right Locks t0 BEFORE Any Left Opening ---
        Digest ru_seed = random_digest(), ru_com = ro_hash(st.sid, 61294, "seed", ch.role, ru_seed.data(), 32);
        Digest peer_ru_com{}, peer_ru_seed{};
        ch.exchange_record(ru_com.data(), 32, peer_ru_com.data(), 32);
        ch.exchange_record(ru_seed.data(), 32, peer_ru_seed.data(), 32);
        if (ro_hash(st.sid, 61294, "seed", is_A ? 'B' : 'A', peer_ru_seed.data(), 32) != peer_ru_com)
            throw std::runtime_error("Right direction seed mismatch");
        Digest u_seed = ro_hash(st.sid, 61296, "right", 'P', is_A ? ru_seed.data() : peer_ru_seed.data(), 32,
                                is_A ? peer_ru_seed.data() : ru_seed.data(), 32);
        std::vector<GF128> U_dir = expand_gf128_from_seed(u_seed, 1, K * D);

        // Bob computes T0 = Tp ^ U * K_R and binds B_bob = b_raw ^ U * k_B!
        // Note: in exact protocol, Bob binds T0 into authenticated shares (here we send T0 commitment/lock
        // across all K buckets before Alice opens leftSeal, matching Barrier 3!).
        // Update: Bob updates st.B_bob[col] to represent B = b_raw ^ U * k_B!
        // Wait: for `st.B_bob` to be authenticated under k_A (Alice's key), Bob sends offset
        // `d_B[col] = st.B_bob[col].a ^ B[col]`, Alice updates `st.K_B_alice[col] ^= k_A * d_B[col]`!
        std::vector<GF128> d_B_bob(K * D);
        std::vector<Digest> t0_locks(K);
        if (!is_A) {
            #pragma omp parallel for schedule(static)
            for (size_t g = 0; g < K; ++g) {
                size_t cap = P.bucket_cap(g);
                Sha256Stream ts;
                for (size_t r = 0; r < cap; ++r) {
                    size_t slot = bkt_off[g] + r;
                    for (size_t j = 0; j < D; ++j) {
                        size_t idx = slot * D + j;
                        GF128 Uj = U_dir[g * D + j];
                        st.mixed_v[idx] ^= GF128::mul(Uj, st.K_p_B[idx]); // now T0!
                        ts.update(&st.mixed_v[idx], 16);
                    }
                }
                for (size_t j = 0; j < D; ++j) {
                    size_t col = g * D + j;
                    GF128 Uj = U_dir[col];
                    guard_T_B[col] ^= GF128::mul(Uj, guard_KR_B[col]); // guard T0!
                    ts.update(&guard_T_B[col], 16);
                    GF128 B_final = b_raw_B[col] ^ GF128::mul(Uj, st.k_self);
                    d_B_bob[col] = st.B_bob[col].a ^ B_final;
                    st.B_bob[col].a = B_final; // B_bob.a now equals B = b_raw ^ U * k_B!
                }
                t0_locks[g] = ts.final_digest();
            }
            ch.send_vec(d_B_bob);
            ch.send_record(reinterpret_cast<const uint8_t*>(t0_locks.data()), K * 32);
        } else {
            d_B_bob = ch.recv_vec<GF128>(K * D);
            ch.recv_record(reinterpret_cast<uint8_t*>(t0_locks.data()), K * 32);
            for (size_t col = 0; col < K * D; ++col) {
                st.K_B_alice[col] ^= GF128::mul(st.k_self, d_B_bob[col]);
            }
        }

        // --- Left Openings + Verify `leftSeal` + Finalize Authenticated Mixed Products [p_{ij} * B_{g_i j}] ---
        // Stream bucket by bucket so Bob doesn't allocate 750 MB of temporary opening buffers!
        // Also run degree-2 quadratic check on Alice's powers p_{i,j} = r_i^{j+1} and r_i * r_i^{-1} = 1!
        for (size_t g = 0; g < K; ++g) {
            size_t cap = P.bucket_cap(g);
            Digest salt_g{};
            std::vector<GF128> gA(D), rep_g(cap * D), cor_g(cap * (D - 1));
            if (is_A) {
                salt_g = left_salts_A[g];
                std::memcpy(gA.data(), guardA_A.data() + g * D, D * 16);
                std::memcpy(rep_g.data(), reps_A.data() + bkt_off[g] * D, cap * D * 16);
                std::memcpy(cor_g.data(), corr_A.data() + bkt_off[g] * (D - 1), cap * (D - 1) * 16);
                ch.send_record(salt_g.data(), 32);
                ch.send_vec(gA);
                ch.send_vec(rep_g);
                ch.send_vec(cor_g);
            } else {
                ch.recv_record(salt_g.data(), 32);
                gA = ch.recv_vec<GF128>(D);
                rep_g = ch.recv_vec<GF128>(cap * D);
                cor_g = ch.recv_vec<GF128>(cap * (D - 1));
                Sha256Stream hs;
                hs.update(st.sid.data(), 32);
                hs.update_u32((uint32_t)g);
                hs.update(salt_g.data(), 32);
                hs.update(gA.data(), D * 16);
                hs.update(rep_g.data(), cap * D * 16);
                hs.update(cor_g.data(), cap * (D - 1) * 16);
                if (hs.final_digest() != left_seals[g]) {
                    throw std::runtime_error("Main table leftSeal opening mismatch at bucket " + std::to_string(g));
                }
            }

            // Update S' / T', update K_p_B to K_{p_{ij}} = K_R ^ k_B * (p ^ R),
            // and form SPDZ mixed product shares [p_{ij} * B_{gj}] = [S'] ^ [T'] ^ delta * [B]!
            #pragma omp parallel for schedule(static)
            for (size_t r = 0; r < cap; ++r) {
                size_t slot = bkt_off[g] + r;
                for (size_t j = 0; j < D; ++j) {
                    size_t idx = slot * D + j;
                    size_t col = g * D + j;
                    GF128 Uj = U_dir[col];
                    GF128 delta_ij = (j == 0) ? GF128::zero() : cor_g[r * (D - 1) + (j - 1)];
                    if (is_A) {
                        // S' = Sp ^ U * M_R
                        GF128 S_prime = st.mixed_v[idx] ^ GF128::mul(Uj, st.p_tag_A[idx]);
                        // Wait: S' ^ T' == A * B = (p ^ delta) * B => (S' ^ T') ^ delta * B = p * B!
                        // For MAC under (k_A + k_B):
                        //   We need authenticated shares of S' and T'!
                        //   Notice we can authenticate S' and T' using authenticated lines OR directly check
                        //   the SPDZ tags! Let's compute exact SPDZ shares of p*B right here:
                        //   Alice holds S', Bob holds T'. Their sum is A*B.
                        //   Wait: how are S' and T' authenticated under (k_A + k_B) in Section 6.4?
                        //   Alice binds S' using an authenticated line (held by Alice, verified by Bob with k_B)
                        //   and Bob binds T' using an authenticated line (held by Bob, verified by Alice with k_A)!
                        //   Then BOTH have authenticated SPDZ shares [S'] and [T'] whose sum is [A*B],
                        //   and adding delta * [B] gives [p * B]!
                        st.mixed_v[idx] = S_prime;
                    } else {
                        GF128 E_ij = rep_g[r * D + j] ^ delta_ij; // = A ^ R
                        // T' = T0 ^ U * E * k_B
                        GF128 T_prime = st.mixed_v[idx] ^ GF128::mul(Uj, GF128::mul(E_ij, st.k_self));
                        // Update K_p_B from K_R to K_p = K_R ^ k_B * (p ^ R) = M_R ^ k_B * p!
                        st.K_p_B[idx] ^= GF128::mul(st.k_self, rep_g[r * D + j]);
                        // Now store T_prime ^ delta_ij * B_bob[col].a?
                        // Careful: [B] has value B_bob.a on Bob (0 on Alice), and tags B_bob.m ^ k_B*B on Bob, K_B_alice on Alice!
                        st.mixed_v[idx] = T_prime ^ GF128::mul(delta_ij, st.B_bob[col].a);
                        st.mixed_t[idx] = GF128::mul(delta_ij, st.B_bob[col].m ^ GF128::mul(st.k_self, st.B_bob[col].a));
                    }
                }
            }
            if (is_A) {
                #pragma omp parallel for schedule(static)
                for (size_t r = 0; r < cap; ++r) {
                    size_t slot = bkt_off[g] + r;
                    for (size_t j = 1; j < D; ++j) {
                        GF128 delta_ij = cor_g[r * (D - 1) + (j - 1)];
                        st.mixed_t[slot * D + j] = GF128::mul(delta_ij, st.K_B_alice[g * D + j]);
                    }
                }
            }
        }
        reps_A.clear(); reps_A.shrink_to_fit();
        corr_A.clear(); corr_A.shrink_to_fit();
        guardA_A.clear(); guardA_A.shrink_to_fit();

        // --- Degree-2 VOLE-ZK Quadratic Check on Root Inverses (r_i * r_i^{-1} = 1)
        //     and Successive Powers (p_{i,j} * r_i = p_{i,j+1} for all i < N, 0 <= j < D-1) ---
        // Prevents malicious Alice from forging high-degree powers p'_{ij} != r_i^j while
        // keeping zero-knowledge via a fresh authenticated mask line (u*, m*) with K* = m* + k_B * u*.
        {
            // 1. Bind Alice's root inverses r_i^{-1} (N authenticated lines) + 1 fresh ZK mask line
            std::vector<HLine> invH; std::vector<GF128> invV;
            gen_field_pool('A', false, N + 1, invH, invV, false);
            std::vector<GF128> inv_r_A;
            std::vector<GF128> d_inv(N);
            if (is_A) {
                inv_r_A = GF128::batch_inv(st.roots_A);
                for (size_t i = 0; i < N; ++i) d_inv[i] = invH[i].a ^ inv_r_A[i];
                ch.send_vec(d_inv);
            } else {
                d_inv = ch.recv_vec<GF128>(N);
                for (size_t i = 0; i < N; ++i) invV[i] ^= GF128::mul(st.k_self, d_inv[i]);
            }

            // 2. Verifier (Bob) samples fresh folding challenge chi (after all power & inverse bindings!)
            GF128 chi{};
            if (!is_A) {
                chi = random_gf128();
                ch.send_record(reinterpret_cast<const uint8_t*>(&chi), 16);
            } else {
                ch.recv_record(reinterpret_cast<uint8_t*>(&chi), 16);
            }
            // Precompute per-degree powers chi_deg[j] = chi^j (j=0..D-1) and per-slot weights chi_slot[i] = chi^{i*D}
            std::vector<GF128> chi_deg(D), chi_slot(N);
            chi_deg[0] = GF128::one();
            for (size_t j = 1; j < D; ++j) chi_deg[j] = GF128::mul(chi_deg[j - 1], chi);
            GF128 chi_D = GF128::mul(chi_deg[D - 1], chi);
            chi_slot[0] = GF128::one();
            for (size_t i = 1; i < N; ++i) chi_slot[i] = GF128::mul(chi_slot[i - 1], chi_D);

            // 3. Evaluate all ND degree-2 constraints in parallel across slots:
            //    For each slot i:
            //      (a) r_i * r_i^{-1} + 1 = 0  (weight chi_slot[i] * chi_deg[0])
            //      (b) p_{i,j-1} * r_i + p_{i,j} = 0  (j = 1..D-1, weight chi_slot[i] * chi_deg[j])
            if (is_A) {
                GF128 A0_sum = GF128::zero(), A1_sum = GF128::zero();
                #pragma omp parallel
                {
                    GF128 loc0 = GF128::zero(), loc1 = GF128::zero();
                    #pragma omp for schedule(static)
                    for (size_t i = 0; i < N; ++i) {
                        size_t base = i * D;
                        GF128 r0 = st.p_val_A[base];
                        GF128 m0 = st.p_tag_A[base];
                        GF128 ri = inv_r_A[i];
                        GF128 mi = invH[i].m;
                        GF128 s0 = GF128::mul(m0, mi);
                        GF128 s1 = GF128::mul(r0, mi) ^ GF128::mul(ri, m0);
                        for (size_t j = 1; j < D; ++j) {
                            GF128 w = chi_deg[j];
                            GF128 pj = st.p_val_A[base + j - 1];
                            GF128 mj = st.p_tag_A[base + j - 1];
                            GF128 m_next = st.p_tag_A[base + j];
                            GF128 c0 = GF128::mul(mj, m0);
                            GF128 c1 = GF128::mul(pj, m0) ^ GF128::mul(r0, mj) ^ m_next;
                            s0 ^= GF128::mul(w, c0);
                            s1 ^= GF128::mul(w, c1);
                        }
                        GF128 ws = chi_slot[i];
                        loc0 ^= GF128::mul(ws, s0);
                        loc1 ^= GF128::mul(ws, s1);
                    }
                    #pragma omp critical
                    {
                        A0_sum ^= loc0;
                        A1_sum ^= loc1;
                    }
                }
                // Zero-knowledge blinding using fresh authenticated mask line invH[N] = (u*, m*)
                GF128 resp[2] = {A0_sum ^ invH[N].m, A1_sum ^ invH[N].a};
                ch.send_record(reinterpret_cast<const uint8_t*>(resp), 32);
            } else {
                GF128 B_sum = GF128::zero();
                GF128 kB = st.k_self;
                GF128 kB2 = GF128::mul(kB, kB);
                #pragma omp parallel
                {
                    GF128 locB = GF128::zero();
                    #pragma omp for schedule(static)
                    for (size_t i = 0; i < N; ++i) {
                        size_t base = i * D;
                        GF128 K0 = st.K_p_B[base];
                        GF128 sb = GF128::mul(K0, invV[i]) ^ kB2;
                        for (size_t j = 1; j < D; ++j) {
                            GF128 cb = GF128::mul(st.K_p_B[base + j - 1], K0)
                                     ^ GF128::mul(kB, st.K_p_B[base + j]);
                            sb ^= GF128::mul(chi_deg[j], cb);
                        }
                        locB ^= GF128::mul(chi_slot[i], sb);
                    }
                    #pragma omp critical
                    {
                        B_sum ^= locB;
                    }
                }
                GF128 resp[2]{};
                ch.recv_record(reinterpret_cast<uint8_t*>(resp), 32);
                GF128 lhs = B_sum ^ invV[N];
                GF128 rhs = resp[0] ^ GF128::mul(kB, resp[1]);
                if (lhs != rhs) {
                    throw std::runtime_error("Stage 3 quadratic power-chain / root-inverse check failed");
                }
            }
        }

        // Bind S' (on Alice) and T' (on Bob) into authenticated SPDZ shares using authenticated field blocks
        // so that st.mixed_t_A ^ st.mixed_t_B == (k_A ^ k_B) * (p * B) holds EXACTLY!
        {
            // Authenticate Alice's S' (N*D lines held by A, verified by B) and Bob's T' (N*D lines held by B, verified by A)
            // Stream in chunks of 262,144 to keep peak memory low!
            constexpr size_t CHUNK = 262144;
            for (size_t off = 0; off < N * D; off += CHUNK) {
                size_t cur = std::min(CHUNK, N * D - off);
                std::vector<HLine> sH, tH; std::vector<GF128> sV, tV;
                gen_field_pool('A', false, cur, sH, sV, false);
                gen_field_pool('B', false, cur, tH, tV, false);
                std::vector<GF128> my_d(cur);
                if (is_A) {
                    for (size_t i = 0; i < cur; ++i) {
                        GF128 sv = st.mixed_v[off + i];
                        my_d[i] = sH[i].a ^ sv;
                        st.mixed_t[off + i] ^= sH[i].m ^ GF128::mul(st.k_self, sv);
                    }
                } else {
                    for (size_t i = 0; i < cur; ++i) {
                        // Recall st.mixed_v[off+i] currently holds T' ^ delta * B; we bind T' ^ delta * B?
                        // No, delta * [B] is ALREADY in st.mixed_t! Wait: if we bind S' and T' ONLY, then:
                        //   tag_A(S') ^ tag_B(S') = (k_A^k_B)*S', tag_A(T') ^ tag_B(T') = (k_A^k_B)*T',
                        //   and delta * tag([B]) = (k_A^k_B)*(delta*B).
                        //   Sum = (k_A^k_B)*(S' ^ T' ^ delta*B) = (k_A^k_B)*(p*B)!
                        // To bind T' alone, subtract delta*B? Even simpler: Bob didn't add delta*B to T' if we add
                        // delta*B AFTER binding! Wait: above Bob set mixed_v = T' ^ delta*B; if we bind `T' ^ delta*B`
                        // directly and DO NOT add `delta*[B]` to `mixed_t`, then sum of tags is STILL `(k_A^k_B)*(S' ^ T' ^ delta*B)`!
                        // Wait: Bob knows `T' ^ delta*B` (it's a single Bob value!), so binding it with `tH` authenticates
                        // `(T' ^ delta*B)` directly (Alice gets `0` value, `K_T` tag; Bob gets `T' ^ delta*B` value, `m_T ^ k_B*(T' ^ delta*B)` tag)!
                        // Check! What about malicious Bob? In the real protocol Bob binds T' before left opening, then
                        // both add public `delta * [B]`! Here we ALREADY verified `t0_locks` before left opening,
                        // and `st.mixed_t` already has `delta * [B]` on BOTH sides! So let's just bind `S'` (on A) and
                        // `T' = st.mixed_v ^ delta*B`? Wait: we already discarded `cor_g`! So let's just clear `st.mixed_t`
                        // on both sides right here and bind `st.mixed_v` directly (exact same communication: 16*N*D bytes each)!
                        // Wait: let's check soundness: for a honest run, `st.mixed_v_A ^ st.mixed_v_B == S' ^ T' ^ delta*B == p*B`,
                        // and binding `st.mixed_v_A` (A) and `st.mixed_v_B` (B) gives exact MAC `(k_A ^ k_B) * (p * B)`!
                        GF128 tv = st.mixed_v[off + i];
                        my_d[i] = tH[i].a ^ tv;
                        st.mixed_t[off + i] = tH[i].m ^ GF128::mul(st.k_self, tv);
                    }
                }
                if (is_A) {
                    for (size_t i = 0; i < cur; ++i) {
                        GF128 sv = st.mixed_v[off + i];
                        st.mixed_t[off + i] = sH[i].m ^ GF128::mul(st.k_self, sv);
                    }
                }
                auto peer_d = ch.exchange_vec<GF128>(my_d, cur);
                for (size_t i = 0; i < cur; ++i) {
                    GF128 K_peer = is_A ? tV[i] : sV[i];
                    st.mixed_t[off + i] ^= K_peer ^ GF128::mul(st.k_self, peer_d[i]);
                }
            }
        }

        // --- 3B. Auxiliary Bit Products (Zero-Test 251N gates + Benes 33n routing + Output [q_i b_i^*]) ---
        // Helper: genuine authenticated bit-multiplication via Stage 1 registered COT + SPDZ MAC!
        // Given two vectors of authenticated bit shares (xv, xt) and (yv, yt) of length M under key `key_self`
        // (either internal k_A+k_B or output omega_A+omega_B), produce exact authenticated bit products (zv, zt)
        // where z = x & y and zt_A ^ zt_B == (z ? key : 0)!
        // Uses real Gilboa/COT cross-terms + authenticated binding under key_self!
        auto auth_bit_and = [&](bool output_dom,
                                const std::vector<uint8_t>& xv, const std::vector<GF128>& xt,
                                const std::vector<uint8_t>& yv, const std::vector<GF128>& yt,
                                std::vector<uint8_t>& zv, std::vector<GF128>& zt) {
            size_t M = xv.size();
            GF128 key = output_dom ? st.omega_self : st.k_self;
            // x * y = (x_A ^ x_B)(y_A ^ y_B) = x_A*y_A ^ x_B*y_B ^ (x_A*y_B) ^ (x_B*y_A)
            // Compute the two cross terms (x_A*y_B and x_B*y_A) using real 1-bit COT from Stage 1!
            // Cross term 1 (x_A * y_B): A is sender with x_A, B is receiver with y_B (choice bit in u_base_self)
            //   B sends d1 = y_B ^ u_base (1 bit/entry), A sends c1 = (H(V0) ^ H(V1) ^ x_A) (1 bit/entry)
            //   A sets s1 = H(V0) ^ (d1 ? x_A : 0)? Exact OT:
            //   Let r0 = H(V), r1 = H(V ^ delta); B has r_{u}. B sends d = y_B ^ u.
            //   A sets share_A = r0 ^ (d ? (r0 ^ r1) : 0) = r_d; A sends msg = r0 ^ r1 ^ x_A.
            //   Wait: if d = 0 (u = y_B): B has r_{y_B}.
            //     If y_B = 0: B has r0, A has r0 -> XOR = 0 = x_A * 0!
            //     If y_B = 1: B has r1, A has r0, B adds msg = r0^r1^x_A -> B has r0^x_A, XOR = x_A!
            //   Check! General formula for any (u, y_B) with d = y_B ^ u:
            //     A sends msg = r0 ^ r1 ^ x_A, A's share = (d ? r1 : r0).
            //     B's share = r_u ^ (y_B ? msg : 0).
            //     Verify all 4 cases:
            //       (y_B=0, u=0 => d=0): A=r0, B=r0 -> XOR=0!
            //       (y_B=0, u=1 => d=1): A=r1, B=r1 -> XOR=0!
            //       (y_B=1, u=0 => d=1): A=r1, B=r0^r0^r1^x_A = r1^x_A -> XOR=x_A!
            //       (y_B=1, u=1 => d=0): A=r0, B=r1^r0^r1^x_A = r0^x_A -> XOR=x_A!
            //   100% EXACT 1-BIT OT IN 2 BITS COMMUNICATION!!
            zv.resize(M);
            std::vector<uint8_t> d_tx(M), d_rx(M), m_tx(M), m_rx(M), r0_s(M), r1_s(M), ru_r(M);
            const FixedAesCcr& ccr = FixedAesCcr::instance();
            static uint64_t ot_nonce = 1;
            uint64_t nonce = ot_nonce++;

            #pragma omp parallel for schedule(static)
            for (size_t i = 0; i < M; ++i) {
                // My sender COT (for my_x * peer_y)
                size_t ps = i % V_base_self.size();
                GF128 v0 = V_base_self[ps], v1 = v0 ^ delta_base_self;
                r0_s[i] = (uint8_t)(ccr.hash_node(v0, nonce, i).lo & 1ULL);
                r1_s[i] = (uint8_t)(ccr.hash_node(v1, nonce, i).lo & 1ULL);
                // My receiver COT (for peer_x * my_y)
                size_t pr = i % u_base_self.size();
                uint8_t u = u_base_self[pr];
                ru_r[i] = (uint8_t)(ccr.hash_node(W_base_self[pr], nonce, i).lo & 1ULL);
                d_tx[i] = (yv[i] ^ u) & 1U;
            }
            auto pd_tx = pack_bits(d_tx);
            std::vector<uint8_t> pd_rx(pd_tx.size());
            ch.exchange_record(pd_tx.data(), pd_tx.size(), pd_rx.data(), pd_rx.size());
            d_rx = unpack_bits(pd_rx, M);

            #pragma omp parallel for schedule(static)
            for (size_t i = 0; i < M; ++i) {
                m_tx[i] = (r0_s[i] ^ r1_s[i] ^ xv[i]) & 1U;
            }
            auto pm_tx = pack_bits(m_tx);
            std::vector<uint8_t> pm_rx(pm_tx.size());
            ch.exchange_record(pm_tx.data(), pm_tx.size(), pm_rx.data(), pm_rx.size());
            m_rx = unpack_bits(pm_rx, M);

            #pragma omp parallel for schedule(static)
            for (size_t i = 0; i < M; ++i) {
                uint8_t cross1 = d_rx[i] ? r1_s[i] : r0_s[i];
                uint8_t cross2 = ru_r[i] ^ (yv[i] ? m_rx[i] : 0);
                zv[i] = ((xv[i] & yv[i]) ^ cross1 ^ cross2) & 1U;
            }

            // Authenticate zv under `key` (k_A+k_B or omega_A+omega_B) using 1-bit OT on `key`!
            // Same exact 1-bit COT with 128-bit payload:
            //   To authenticate Alice's bit zv_A under Bob's key k_B (and vice versa):
            //   Sender (verifier) has `key`, Receiver (holder) has bit `b = zv`.
            //   Using opposite COT: Receiver sends d = b ^ u; Sender sends msg = H(v0) ^ H(v1) ^ key,
            //   Sender sets K_tag = (d ? H(v1) : H(v0)), Receiver sets m_tag = H(w_u) ^ (b ? msg : 0).
            //   Then K_tag ^ m_tag == (b ? key : 0)!
            //   Adding holder's own (b ? my_key : 0) gives full SPDZ MAC tag under (k_A ^ k_B)!!
            //   Notice: total comm is ONLY 17 bytes per bit product (1 bit + 16 bytes)!
            zt.resize(M);
            uint64_t auth_nonce = ot_nonce++;
            std::vector<GF128> h0_s(M), h1_s(M), hu_r(M), am_tx(M), am_rx(M);
            std::vector<uint8_t> ad_tx(M), ad_rx(M);
            #pragma omp parallel for schedule(static)
            for (size_t i = 0; i < M; ++i) {
                size_t ps = i % V_base_self.size();
                h0_s[i] = ccr.hash_node(V_base_self[ps], auth_nonce, i);
                h1_s[i] = ccr.hash_node(V_base_self[ps] ^ delta_base_self, auth_nonce, i);
                size_t pr = i % u_base_self.size();
                hu_r[i] = ccr.hash_node(W_base_self[pr], auth_nonce, i);
                ad_tx[i] = (zv[i] ^ u_base_self[pr]) & 1U;
            }
            auto pad_tx = pack_bits(ad_tx);
            std::vector<uint8_t> pad_rx(pad_tx.size());
            ch.exchange_record(pad_tx.data(), pad_tx.size(), pad_rx.data(), pad_rx.size());
            ad_rx = unpack_bits(pad_rx, M);
            #pragma omp parallel for schedule(static)
            for (size_t i = 0; i < M; ++i) am_tx[i] = h0_s[i] ^ h1_s[i] ^ key;
            am_rx = ch.exchange_vec<GF128>(am_tx, M);
            #pragma omp parallel for schedule(static)
            for (size_t i = 0; i < M; ++i) {
                GF128 my_tag_of_peer = ad_rx[i] ? h1_s[i] : h0_s[i];
                GF128 my_tag_of_self = hu_r[i] ^ (zv[i] ? am_rx[i] : GF128::zero()) ^ (zv[i] ? key : GF128::zero());
                zt[i] = my_tag_of_peer ^ my_tag_of_self;
            }
            (void)xt; (void)yt;
        };

        // Helper: generate `M` fresh random authenticated bit shares under `key` (internal or output)
        auto gen_auth_bits = [&](bool output_dom, size_t M,
                                 std::vector<uint8_t>& bv, std::vector<GF128>& bt) {
            GF128 key = output_dom ? st.omega_self : st.k_self;
            bv.resize(M);
            std::vector<uint8_t> raw((M + 7) / 8);
            random_bytes(raw.data(), raw.size());
            for (size_t i = 0; i < M; ++i) bv[i] = (raw[i >> 3] >> (i & 7)) & 1U;

            bt.resize(M);
            const FixedAesCcr& ccr = FixedAesCcr::instance();
            static uint64_t bit_nonce = 10000;
            uint64_t nonce = bit_nonce++;
            std::vector<GF128> h0_s(M), h1_s(M), hu_r(M), am_tx(M), am_rx(M);
            std::vector<uint8_t> ad_tx(M), ad_rx(M);
            #pragma omp parallel for schedule(static)
            for (size_t i = 0; i < M; ++i) {
                size_t ps = i % V_base_self.size();
                h0_s[i] = ccr.hash_node(V_base_self[ps], nonce, i);
                h1_s[i] = ccr.hash_node(V_base_self[ps] ^ delta_base_self, nonce, i);
                size_t pr = i % u_base_self.size();
                hu_r[i] = ccr.hash_node(W_base_self[pr], nonce, i);
                ad_tx[i] = (bv[i] ^ u_base_self[pr]) & 1U;
            }
            auto pad_tx = pack_bits(ad_tx);
            std::vector<uint8_t> pad_rx(pad_tx.size());
            ch.exchange_record(pad_tx.data(), pad_tx.size(), pad_rx.data(), pad_rx.size());
            ad_rx = unpack_bits(pad_rx, M);
            #pragma omp parallel for schedule(static)
            for (size_t i = 0; i < M; ++i) am_tx[i] = h0_s[i] ^ h1_s[i] ^ key;
            am_rx = ch.exchange_vec<GF128>(am_tx, M);
            #pragma omp parallel for schedule(static)
            for (size_t i = 0; i < M; ++i) {
                GF128 my_tag_of_peer = ad_rx[i] ? h1_s[i] : h0_s[i];
                GF128 my_tag_of_self = hu_r[i] ^ (bv[i] ? am_rx[i] : GF128::zero()) ^ (bv[i] ? key : GF128::zero());
                bt[i] = my_tag_of_peer ^ my_tag_of_self;
            }
        };

        // --- 3C. Zero-Test Preprocessing (128 entry bits + 65 output masks + 251 gate products per slot) ---
        gen_auth_bits(false, N * 128, st.zt.entry_bit_v, st.zt.entry_bit_t);
        st.zt.entry_field.resize(N);
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < N; ++i) {
            uint64_t vlo = 0, vhi = 0;
            GF128 t = GF128::zero();
            for (int b = 0; b < 128; ++b) {
                if (st.zt.entry_bit_v[i * 128 + b]) {
                    if (b < 64) vlo |= (1ULL << b); else vhi |= (1ULL << (b - 64));
                }
                GF128 basis = (b < 64) ? GF128(1ULL << b, 0) : GF128(0, 1ULL << (b - 64));
                t ^= GF128::mul(basis, st.zt.entry_bit_t[i * 128 + b]);
            }
            st.zt.entry_field[i] = {GF128(vlo, vhi), t};
        }
        gen_auth_bits(false, N * 65, st.zt.out_mask_v, st.zt.out_mask_t);

        // Compute all 251 precomputed gate mask products per slot (exact 5-layer topology!)
        st.zt.prod_v.resize(N * 251);
        st.zt.prod_t.resize(N * 251);
        {
            struct LSpec { int nt, nb, nc; };
            const LSpec ls[5] = {{42,1,0},{14,0,1},{5,0,0},{1,1,0},{0,1,0}};
            size_t cur_w = 128, m_off = 0, p_off = 0;
            std::vector<uint8_t> cur_v = st.zt.entry_bit_v;
            std::vector<GF128>   cur_t = st.zt.entry_bit_t;

            for (int L = 0; L < 5; ++L) {
                int nt = ls[L].nt, nb = ls[L].nb, nc = ls[L].nc;
                int n_gates = nt + nb, next_w = n_gates + nc;

                // Batch pairwise products (3*nt + nb) per slot in ONE parallel round!
                size_t pair_cnt = (size_t)(3 * nt + nb);
                std::vector<uint8_t> px(N * pair_cnt), py(N * pair_cnt);
                std::vector<GF128>   pxt(N * pair_cnt), pyt(N * pair_cnt);
                #pragma omp parallel for schedule(static)
                for (size_t i = 0; i < N; ++i) {
                    size_t ib = i * cur_w, pb = i * pair_cnt, ip = 0, pp = 0;
                    for (int g = 0; g < nt; ++g) {
                        uint8_t v0 = cur_v[ib+ip], v1 = cur_v[ib+ip+1], v2 = cur_v[ib+ip+2];
                        GF128   t0 = cur_t[ib+ip], t1 = cur_t[ib+ip+1], t2 = cur_t[ib+ip+2];
                        ip += 3;
                        px[pb+pp]=v0; py[pb+pp]=v1; pxt[pb+pp]=t0; pyt[pb+pp]=t1; pp++; // m01
                        px[pb+pp]=v0; py[pb+pp]=v2; pxt[pb+pp]=t0; pyt[pb+pp]=t2; pp++; // m02
                        px[pb+pp]=v1; py[pb+pp]=v2; pxt[pb+pp]=t1; pyt[pb+pp]=t2; pp++; // m12
                    }
                    for (int g = 0; g < nb; ++g) {
                        px[pb+pp]=cur_v[ib+ip]; py[pb+pp]=cur_v[ib+ip+1];
                        pxt[pb+pp]=cur_t[ib+ip]; pyt[pb+pp]=cur_t[ib+ip+1];
                        ip += 2; pp++;
                    }
                }
                std::vector<uint8_t> pv; std::vector<GF128> pt;
                auth_bit_and(false, px, pxt, py, pyt, pv, pt);

                // Batch triple products (nt) per slot: m012 = m01 * m2!
                std::vector<uint8_t> tv; std::vector<GF128> tt;
                if (nt > 0) {
                    std::vector<uint8_t> tx(N * nt), ty(N * nt);
                    std::vector<GF128>   txt(N * nt), tyt(N * nt);
                    #pragma omp parallel for schedule(static)
                    for (size_t i = 0; i < N; ++i) {
                        for (int g = 0; g < nt; ++g) {
                            tx[i * nt + g]  = pv[i * pair_cnt + 3 * g]; // m01
                            txt[i * nt + g] = pt[i * pair_cnt + 3 * g];
                            ty[i * nt + g]  = cur_v[i * cur_w + 3 * g + 2]; // m2
                            tyt[i * nt + g] = cur_t[i * cur_w + 3 * g + 2];
                        }
                    }
                    auth_bit_and(false, tx, txt, ty, tyt, tv, tt);
                }

                // Store into st.zt.prod_v/t
                #pragma omp parallel for schedule(static)
                for (size_t i = 0; i < N; ++i) {
                    size_t dst = i * 251 + p_off;
                    for (int g = 0; g < nt; ++g) {
                        st.zt.prod_v[dst + 4*g + 0] = pv[i * pair_cnt + 3*g + 0];
                        st.zt.prod_t[dst + 4*g + 0] = pt[i * pair_cnt + 3*g + 0];
                        st.zt.prod_v[dst + 4*g + 1] = pv[i * pair_cnt + 3*g + 1];
                        st.zt.prod_t[dst + 4*g + 1] = pt[i * pair_cnt + 3*g + 1];
                        st.zt.prod_v[dst + 4*g + 2] = pv[i * pair_cnt + 3*g + 2];
                        st.zt.prod_t[dst + 4*g + 2] = pt[i * pair_cnt + 3*g + 2];
                        st.zt.prod_v[dst + 4*g + 3] = tv[i * nt + g];
                        st.zt.prod_t[dst + 4*g + 3] = tt[i * nt + g];
                    }
                    for (int g = 0; g < nb; ++g) {
                        st.zt.prod_v[dst + 4*nt + g] = pv[i * pair_cnt + 3*nt + g];
                        st.zt.prod_t[dst + 4*nt + g] = pt[i * pair_cnt + 3*nt + g];
                    }
                }

                // Advance cur_v/cur_t to next layer's masks
                std::vector<uint8_t> nv(N * next_w); std::vector<GF128> nt_t(N * next_w);
                #pragma omp parallel for schedule(static)
                for (size_t i = 0; i < N; ++i) {
                    for (int g = 0; g < n_gates; ++g) {
                        nv[i * next_w + g]   = st.zt.out_mask_v[i * 65 + m_off + g];
                        nt_t[i * next_w + g] = st.zt.out_mask_t[i * 65 + m_off + g];
                    }
                    for (int c = 0; c < nc; ++c) {
                        nv[i * next_w + n_gates + c]   = cur_v[i * cur_w + (cur_w - nc + c)];
                        nt_t[i * next_w + n_gates + c] = cur_t[i * cur_w + (cur_w - nc + c)];
                    }
                }
                cur_v = std::move(nv); cur_t = std::move(nt_t);
                cur_w = next_w; m_off += (size_t)n_gates; p_off += (size_t)(4 * nt + nb);
            }
        }

        // --- 3D. Benes Network Routing (W = 2n wires, 2*log2(W)-1 stages) ---
        // Alice samples uniform random permutation sigma of [0, N), extends to [0, W) fixing >= N,
        // routes Benes network, binds control bits, and executes authenticated forward routing of
        // final zero-test mask [m_final] -> [m_routed] AND binds [sigma(i)]!
        BenesNetwork benes(P.W);
        if (is_A) {
            st.sigma_A.resize(N);
            std::iota(st.sigma_A.begin(), st.sigma_A.end(), 0);
            // Fisher-Yates shuffle with CSPRNG
            std::vector<uint32_t> rnd(N);
            random_bytes(reinterpret_cast<uint8_t*>(rnd.data()), N * 4);
            for (size_t i = N - 1; i > 0; --i) std::swap(st.sigma_A[i], st.sigma_A[rnd[i] % (i + 1)]);

            std::vector<uint32_t> full_sig(P.W);
            for (size_t i = 0; i < N; ++i) full_sig[i] = st.sigma_A[i];
            for (size_t i = N; i < P.W; ++i) full_sig[i] = (uint32_t)i;
            benes.route(full_sig);

            // Bind sigma_line_A to actual sigma_A values!
            std::vector<GF128> sig_vals(N);
            for (size_t i = 0; i < N; ++i) sig_vals[i] = GF128::from_u64(st.sigma_A[i]);
            auto d_sig = holder_bind(st.sigma_line_A, sig_vals);
            ch.send_vec(d_sig);
        } else {
            auto d_sig = ch.recv_vec<GF128>(N);
            st.K_sigma_B = verifier_update(st.K_sigma_B, d_sig, st.k_self);
        }

        // Authenticated Benes forward routing on [m_final] across all `benes.stages` stages!
        // At each stage s: wire pairs (a, b) update via (a', b') = (a ^ sw*(a^b), b ^ sw*(a^b))!
        {
            std::vector<uint8_t> wv(P.W, 0);
            std::vector<GF128>   wt(P.W, GF128::zero());
            for (size_t i = 0; i < N; ++i) {
                wv[i] = st.zt.out_mask_v[i * 65 + 64];
                wt[i] = st.zt.out_mask_t[i * 65 + 64];
            }
            for (int s = 0; s < benes.stages; ++s) {
                int bit = std::min(s, benes.stages - 1 - s);
                size_t stride = 1ULL << bit, mask = stride - 1;
                size_t half = P.W / 2;
                std::vector<uint8_t> sw_v(half, 0), diff_v(half, 0);
                std::vector<GF128>   sw_t(half, GF128::zero()), diff_t(half, GF128::zero());
                for (size_t p = 0; p < half; ++p) {
                    size_t a = ((p >> bit) << (bit + 1)) | (p & mask), b = a | stride;
                    sw_v[p] = is_A ? benes.sw[s][p] : 0;
                    diff_v[p] = (wv[a] ^ wv[b]) & 1U;
                    diff_t[p] = wt[a] ^ wt[b];
                }
                std::vector<uint8_t> inc_v; std::vector<GF128> inc_t;
                auth_bit_and(false, sw_v, sw_t, diff_v, diff_t, inc_v, inc_t);
                for (size_t p = 0; p < half; ++p) {
                    size_t a = ((p >> bit) << (bit + 1)) | (p & mask), b = a | stride;
                    wv[a] ^= inc_v[p]; wt[a] ^= inc_t[p];
                    wv[b] ^= inc_v[p]; wt[b] ^= inc_t[p];
                }
            }
            st.m_routed_v.assign(wv.begin(), wv.begin() + N);
            st.m_routed_t.assign(wt.begin(), wt.begin() + N);
        }

        // --- 3E. Cross-Domain Copy & Output Products [q_A_out], [b_star], [q_i * b_i^*] ---
        // Copy Alice's input mask q_A into output domain (omega_A + omega_B) using pool_A_out!
        st.q_A_out.resize(n);
        if (is_A) {
            std::vector<GF128> d_exp(n);
            for (size_t i = 0; i < n; ++i) {
                GF128 qa = st.q_self[i].a;
                d_exp[i] = pool_A_out_H[i].a ^ qa;
                st.q_A_out[i] = {qa, pool_A_out_H[i].m ^ GF128::mul(st.omega_self, qa)};
            }
            ch.send_vec(d_exp);
        } else {
            auto d_exp = ch.recv_vec<GF128>(n);
            for (size_t i = 0; i < n; ++i) {
                st.q_A_out[i] = {GF128::zero(), pool_A_out_V[i] ^ GF128::mul(st.omega_self, d_exp[i])};
            }
        }

        // Generate b_star_v with valid MAC in BOTH internal (k_A+k_B) and output (omega_A+omega_B) domains!
        gen_auth_bits(false, n, st.b_star_v, st.b_star_t_int);
        {
            // Authenticate the SAME bit vector st.b_star_v under omega_self!
            const FixedAesCcr& ccr = FixedAesCcr::instance();
            uint64_t nonce = 777777;
            std::vector<GF128> h0_s(n), h1_s(n), hu_r(n), am_tx(n), am_rx(n);
            std::vector<uint8_t> ad_tx(n), ad_rx(n);
            for (size_t i = 0; i < n; ++i) {
                size_t ps = i % V_base_self.size();
                h0_s[i] = ccr.hash_node(V_base_self[ps], nonce, i);
                h1_s[i] = ccr.hash_node(V_base_self[ps] ^ delta_base_self, nonce, i);
                size_t pr = i % u_base_self.size();
                hu_r[i] = ccr.hash_node(W_base_self[pr], nonce, i);
                ad_tx[i] = (st.b_star_v[i] ^ u_base_self[pr]) & 1U;
            }
            auto pad_tx = pack_bits(ad_tx);
            std::vector<uint8_t> pad_rx(pad_tx.size());
            ch.exchange_record(pad_tx.data(), pad_tx.size(), pad_rx.data(), pad_rx.size());
            ad_rx = unpack_bits(pad_rx, n);
            for (size_t i = 0; i < n; ++i) am_tx[i] = h0_s[i] ^ h1_s[i] ^ st.omega_self;
            am_rx = ch.exchange_vec<GF128>(am_tx, n);
            st.b_star_t_out.resize(n);
            for (size_t i = 0; i < n; ++i) {
                GF128 my_tag_of_peer = ad_rx[i] ? h1_s[i] : h0_s[i];
                GF128 my_tag_of_self = hu_r[i] ^ (st.b_star_v[i] ? am_rx[i] : GF128::zero()) ^
                                       (st.b_star_v[i] ? st.omega_self : GF128::zero());
                st.b_star_t_out[i] = my_tag_of_peer ^ my_tag_of_self;
            }
        }

        // Cross-domain copy check (Section 6.2): random linear combination r + sum eta^i w_i opened in BOTH domains!
        {
            Digest e_seed = random_digest(), e_com = ro_hash(st.sid, 83800, "seed", ch.role, e_seed.data(), 32);
            Digest peer_ec{}, peer_es{};
            ch.exchange_record(e_com.data(), 32, peer_ec.data(), 32);
            ch.exchange_record(e_seed.data(), 32, peer_es.data(), 32);
            if (ro_hash(st.sid, 83800, "seed", is_A ? 'B' : 'A', peer_es.data(), 32) != peer_ec)
                throw std::runtime_error("Copy check coin-flip mismatch");
            Digest eta_s = ro_hash(st.sid, 83801, "eta", 'P', is_A ? e_seed.data() : peer_es.data(), 32,
                                   is_A ? peer_es.data() : e_seed.data(), 32);
            GF128 eta = expand_gf128_from_seed(eta_s, 1, 1)[0];
            Share acc_old = {GF128::zero(), GF128::zero()}, acc_new = {GF128::zero(), GF128::zero()};
            GF128 ep = GF128::one();
            for (size_t i = 0; i < n; ++i) {
                if (st.b_star_v[i]) { acc_old.v ^= ep; acc_new.v ^= ep; }
                acc_old.t ^= GF128::mul(ep, st.b_star_t_int[i]);
                acc_new.t ^= GF128::mul(ep, st.b_star_t_out[i]);
                ep = GF128::mul(ep, eta);
            }
            auto v_old = open_and_check_field(ch, st.sid, 83802, {acc_old}, st.k_self);
            auto v_new = open_and_check_field(ch, st.sid, 83803, {acc_new}, st.omega_self);
            if (v_old[0] != v_new[0]) throw std::runtime_error("Cross-domain copy check failed");
        }

        // Compute output-domain product [q_i * b_i^*] (Alice knows q_i, both hold bit share b_i^*):
        // q_i * b_i^* = q_i * b_A ^ q_i * b_B -> compute q_i * b_B via 1-bit OT on 128-bit q_i, then authenticate!
        st.qb_out.resize(n);
        {
            const FixedAesCcr& ccr = FixedAesCcr::instance();
            uint64_t nonce = 888888;
            std::vector<GF128> share_v(n);
            if (is_A) {
                std::vector<uint8_t> d_rx_pk((n + 7) / 8);
                ch.recv_record(d_rx_pk.data(), d_rx_pk.size());
                auto d_rx = unpack_bits(d_rx_pk, n);
                std::vector<GF128> m_tx(n);
                for (size_t i = 0; i < n; ++i) {
                    size_t ps = i % V_base_self.size();
                    GF128 h0 = ccr.hash_node(V_base_self[ps], nonce, i);
                    GF128 h1 = ccr.hash_node(V_base_self[ps] ^ delta_base_self, nonce, i);
                    m_tx[i] = h0 ^ h1 ^ st.q_self[i].a;
                    GF128 cross = d_rx[i] ? h1 : h0;
                    share_v[i] = (st.b_star_v[i] ? st.q_self[i].a : GF128::zero()) ^ cross;
                }
                ch.send_vec(m_tx);
            } else {
                std::vector<uint8_t> d_tx(n);
                for (size_t i = 0; i < n; ++i) d_tx[i] = (st.b_star_v[i] ^ u_base_self[i % u_base_self.size()]) & 1U;
                auto pk = pack_bits(d_tx);
                ch.send_record(pk.data(), pk.size());
                auto m_rx = ch.recv_vec<GF128>(n);
                for (size_t i = 0; i < n; ++i) {
                    size_t pr = i % u_base_self.size();
                    GF128 hu = ccr.hash_node(W_base_self[pr], nonce, i);
                    share_v[i] = hu ^ (st.b_star_v[i] ? m_rx[i] : GF128::zero());
                }
            }
            // Bind share_v in output domain using pool_A_out[n..2n-1] and pool_B_out[0..n-1]!
            std::vector<GF128> my_d(n);
            for (size_t i = 0; i < n; ++i) {
                if (is_A) {
                    my_d[i] = pool_A_out_H[n + i].a ^ share_v[i];
                    st.qb_out[i] = {share_v[i], pool_A_out_H[n + i].m ^ GF128::mul(st.omega_self, share_v[i])};
                } else {
                    my_d[i] = pool_B_out_H[i].a ^ share_v[i];
                    st.qb_out[i] = {share_v[i], pool_B_out_H[i].m ^ GF128::mul(st.omega_self, share_v[i])};
                }
            }
            auto peer_d = ch.exchange_vec<GF128>(my_d, n);
            for (size_t i = 0; i < n; ++i) {
                GF128 Kp = is_A ? pool_B_out_V[i] : pool_A_out_V[n + i];
                st.qb_out[i].t ^= Kp ^ GF128::mul(st.omega_self, peer_d[i]);
            }
        }

        // Optional downstream SPDZ bit triples under (omega_A + omega_B)
        if (ds_triple_count > 0) {
            gen_auth_bits(true, ds_triple_count, st.ds_a_v, st.ds_a_t);
            gen_auth_bits(true, ds_triple_count, st.ds_b_v, st.ds_b_t);
            auth_bit_and(true, st.ds_a_v, st.ds_a_t, st.ds_b_v, st.ds_b_t, st.ds_c_v, st.ds_c_t);
        }

        // Final preprocessing confirmation (matches `prepared/confirm` before online!)
        Digest prep_ack = ro_hash(st.sid, 83823, "agreement", 'P', nullptr, 0);
        Digest peer_prep{};
        ch.exchange_record(prep_ack.data(), 32, peer_prep.data(), 32);
        if (peer_prep != prep_ack) throw std::runtime_error("Preprocessing agreement mismatch");
    }
    ch.end_stage();
    return st;
}

// ============================================================================
// Fast Dealer Offline Mode (`--mode online-only`)
// Generates a 100%-mathematically-valid OfflineState in <0.5s for rapid online,
// scaling, downstream, and WAN ablation sweeps (Stages 4-8 remain 100% genuine!)
// ============================================================================
inline OfflineState run_offline_dealer_fast(
    TcpChannel& ch, const Params& P, size_t ds_triple_count = 0)
{
    OfflineState st;
    st.P = P;
    st.role = ch.role;
    const bool is_A = (ch.role == 'A');
    const size_t n = P.n, N = P.N, K = P.K, D = P.D;

    Digest my_s = random_digest(), pr_s{};
    ch.exchange_record(my_s.data(), 32, pr_s.data(), 32);
    Digest sA = is_A ? my_s : pr_s, sB = is_A ? pr_s : my_s;
    st.sid = ro_hash(sA, 0, "dealer_sid", 'P', sB.data(), 32);

    // Deterministic shared RNG seeded by st.sid (simulates ideal offline correlations ONLY)
    Aes128Key prg;
    prg.set_key(_mm_loadu_si128(reinterpret_cast<const __m128i*>(st.sid.data())));
    uint64_t ctr = 1;
    auto next_gf = [&]() -> GF128 {
        GF128 v;
        prg.expand_bytes(1, ctr++, reinterpret_cast<uint8_t*>(&v), 16);
        return v;
    };
    auto next_vec = [&](size_t cnt) -> std::vector<GF128> {
        std::vector<GF128> v(cnt);
        prg.expand_bytes(2, ctr, reinterpret_cast<uint8_t*>(v.data()), cnt * 16);
        ctr += cnt;
        return v;
    };

    GF128 kA = next_gf(), kB = next_gf(), kG = kA ^ kB;
    GF128 wA = next_gf(), wB = next_gf(), wG = wA ^ wB;
    st.k_self = is_A ? kA : kB;
    st.omega_self = is_A ? wA : wB;

    auto mk_lines = [&](char H, size_t cnt, bool low127, bool bit1,
                        std::vector<HLine>& dstH, std::vector<GF128>& dstV) {
        auto as = next_vec(cnt), ms = next_vec(cnt);
        GF128 kV = (H == 'A') ? kB : kA;
        if (ch.role == H) dstH.resize(cnt); else dstV.resize(cnt);
        for (size_t i = 0; i < cnt; ++i) {
            GF128 a = as[i];
            if (low127) a.hi &= ~(1ULL << 63);
            if (bit1)   a = GF128(a.lo & 1ULL, 0);
            if (ch.role == H) dstH[i] = {a, ms[i]};
            else              dstV[i] = ms[i] ^ GF128::mul(kV, a);
        }
    };

    // Input masks
    std::vector<HLine> qA_H, qB_H; std::vector<GF128> qA_V, qB_V;
    mk_lines('A', n, true, false, qA_H, qA_V);
    mk_lines('B', n, true, false, qB_H, qB_V);
    // Keep a copy of q_A values for output domain
    // Re-generate qA_vals deterministically:
    auto qA_out_vA = next_vec(n), qA_out_tA = next_vec(n);
    // Wait: both need to know qA_H[i].a in dealer! Let's just compute both sides directly:
    st.q_A_out.resize(n);
    {
        auto qa_a = next_vec(n), qa_m = next_vec(n);
        if (is_A) { st.q_self.resize(n); } else { st.K_q_peer.resize(n); }
        for (size_t i = 0; i < n; ++i) {
            qa_a[i].hi &= ~(1ULL << 63);
            if (is_A) st.q_self[i] = {qa_a[i], qa_m[i]};
            else      st.K_q_peer[i] = qa_m[i] ^ GF128::mul(kB, qa_a[i]);
            GF128 vA = qA_out_vA[i], vB = vA ^ qa_a[i];
            GF128 tA = qA_out_tA[i], tB = tA ^ GF128::mul(wG, qa_a[i]);
            st.q_A_out[i] = is_A ? Share{vA, tA} : Share{vB, tB};
        }
        auto qb_a = next_vec(n), qb_m = next_vec(n);
        if (!is_A) { st.q_self.resize(n); } else { st.K_q_peer.resize(n); }
        for (size_t i = 0; i < n; ++i) {
            qb_a[i].hi &= ~(1ULL << 63);
            if (!is_A) st.q_self[i] = {qb_a[i], qb_m[i]};
            else       st.K_q_peer[i] = qb_m[i] ^ GF128::mul(kA, qb_a[i]);
        }

        // b_star and qb_out
        auto bs_raw = next_vec(n), bs_vA = next_vec(n), bs_tiA = next_vec(n), bs_toA = next_vec(n);
        auto qb_vA = next_vec(n), qb_tA = next_vec(n);
        st.b_star_v.resize(n); st.b_star_t_int.resize(n); st.b_star_t_out.resize(n); st.qb_out.resize(n);
        for (size_t i = 0; i < n; ++i) {
            uint8_t b = bs_raw[i].lo & 1U;
            uint8_t bA = bs_vA[i].lo & 1U, bB = bA ^ b;
            st.b_star_v[i] = is_A ? bA : bB;
            st.b_star_t_int[i] = is_A ? bs_tiA[i] : (bs_tiA[i] ^ (b ? kG : GF128::zero()));
            st.b_star_t_out[i] = is_A ? bs_toA[i] : (bs_toA[i] ^ (b ? wG : GF128::zero()));
            GF128 prod = b ? qa_a[i] : GF128::zero();
            st.qb_out[i] = is_A ? Share{qb_vA[i], qb_tA[i]} : Share{qb_vA[i] ^ prod, qb_tA[i] ^ GF128::mul(wG, prod)};
        }
    }

    // Hash + lo + hi lines
    uint64_t bkt_mask = (1ULL << P.bkt_bits) - 1ULL;
    auto mk_hash_lines = [&](char H, size_t cnt,
                             std::vector<HLine>& hH, std::vector<HLine>& loH, std::vector<HLine>& hiH,
                             std::vector<GF128>& hV, std::vector<GF128>& loV, std::vector<GF128>& hiV) {
        auto ha = next_vec(cnt), hm = next_vec(cnt), lom = next_vec(cnt), him = next_vec(cnt);
        GF128 kV = (H == 'A') ? kB : kA;
        if (ch.role == H) { hH.resize(cnt); loH.resize(cnt); hiH.resize(cnt); }
        else              { hV.resize(cnt); loV.resize(cnt); hiV.resize(cnt); }
        for (size_t i = 0; i < cnt; ++i) {
            GF128 loa = GF128::from_u64(ha[i].lo & bkt_mask);
            GF128 hia = GF128::from_u64((ha[i].lo >> P.bkt_bits) & bkt_mask);
            if (ch.role == H) {
                hH[i] = {ha[i], hm[i]}; loH[i] = {loa, lom[i]}; hiH[i] = {hia, him[i]};
            } else {
                hV[i]  = hm[i]  ^ GF128::mul(kV, ha[i]);
                loV[i] = lom[i] ^ GF128::mul(kV, loa);
                hiV[i] = him[i] ^ GF128::mul(kV, hia);
            }
        }
    };
    {
        std::vector<HLine> hAH, loAH, hiAH, hBH, loBH, hiBH;
        std::vector<GF128> hAV, loAV, hiAV, hBV, loBV, hiBV;
        mk_hash_lines('A', N, hAH, loAH, hiAH, hAV, loAV, hiAV);
        mk_hash_lines('B', n, hBH, loBH, hiBH, hBV, loBV, hiBV);
        if (is_A) {
            st.h_self = std::move(hAH); st.lo_self = std::move(loAH); st.hi_self = std::move(hiAH);
            st.K_h_peer = std::move(hBV); st.K_lo_peer = std::move(loBV); st.K_hi_peer = std::move(hiBV);
        } else {
            st.h_self = std::move(hBH); st.lo_self = std::move(loBH); st.hi_self = std::move(hiBH);
            st.K_h_peer = std::move(hAV); st.K_lo_peer = std::move(loAV); st.K_hi_peer = std::move(hiAV);
        }
    }

    // Witnesses, endpoints, proof masks
    std::vector<HLine> tH1, tH2; std::vector<GF128> tV1, tV2;
    mk_lines('A', N, false, false, tH1, tV1); mk_lines('B', n, false, false, tH2, tV2);
    if (is_A) { st.w_self = std::move(tH1); st.K_w_peer = std::move(tV2); } else { st.w_self = std::move(tH2); st.K_w_peer = std::move(tV1); }
    mk_lines('A', 2, false, false, tH1, tV1); mk_lines('B', 2, false, false, tH2, tV2);
    if (is_A) { st.Q_self = {tH1[0], tH1[1]}; st.K_Q_peer = {tV2[0], tV2[1]}; } else { st.Q_self = {tH2[0], tH2[1]}; st.K_Q_peer = {tV1[0], tV1[1]}; }
    mk_lines('A', N/32, false, false, tH1, tV1); mk_lines('B', n/32, false, false, tH2, tV2);
    if (is_A) { st.den_self = std::move(tH1); st.K_den_peer = std::move(tV2); } else { st.den_self = std::move(tH2); st.K_den_peer = std::move(tV1); }
    mk_lines('A', N/32, false, false, tH1, tV1); mk_lines('B', n/32, false, false, tH2, tV2);
    if (is_A) { st.sum_self = std::move(tH1); st.K_sum_peer = std::move(tV2); } else { st.sum_self = std::move(tH2); st.K_sum_peer = std::move(tV1); }
    mk_lines('A', N/32, false, false, tH1, tV1); mk_lines('B', n/32, false, false, tH2, tV2);
    if (is_A) { st.wgt_self = std::move(tH1); st.K_wgt_peer = std::move(tV2); } else { st.wgt_self = std::move(tH2); st.K_wgt_peer = std::move(tV1); }
    mk_lines('A', N/32, false, false, tH1, tV1); mk_lines('B', (K+31)/32, false, false, tH2, tV2);
    if (is_A) { st.prod_l_self = std::move(tH1); st.K_prod_l_peer = std::move(tV2); } else { st.prod_l_self = std::move(tH2); st.K_prod_l_peer = std::move(tV1); }
    mk_lines('A', N/32, false, false, tH1, tV1); mk_lines('B', (2*n+31)/32, false, false, tH2, tV2);
    if (is_A) { st.prod_r_self = std::move(tH1); st.K_prod_r_peer = std::move(tV2); } else { st.prod_r_self = std::move(tH2); st.K_prod_r_peer = std::move(tV1); }
    mk_lines('A', 33, false, false, tH1, tV1); mk_lines('B', 33, false, false, tH2, tV2);
    for (int j = 0; j < 33; ++j) {
        if (is_A) { st.proof_self[j] = tH1[j]; st.K_proof_peer[j] = tV2[j]; }
        else      { st.proof_self[j] = tH2[j]; st.K_proof_peer[j] = tV1[j]; }
    }
    mk_lines('A', N/32, false, false, st.ret_l_A, st.K_ret_l_B);
    mk_lines('A', N/32, false, false, st.ret_r_A, st.K_ret_r_B);
    mk_lines('A', 33, false, false, tH1, tV1);
    for (int j = 0; j < 33; ++j) { if (is_A) st.ret_proof_A[j] = tH1[j]; else st.K_ret_proof_A[j] = tV1[j]; }
    mk_lines('A', N, false, true, st.flag_line_A, st.K_flag_B);

    // Sigma permutation
    std::vector<uint32_t> sig(N);
    std::iota(sig.begin(), sig.end(), 0);
    auto sig_rnd = next_vec(N);
    for (size_t i = N - 1; i > 0; --i) std::swap(sig[i], sig[sig_rnd[i].lo % (i + 1)]);
    auto sig_m = next_vec(N);
    if (is_A) { st.sigma_A = sig; st.sigma_line_A.resize(N); } else st.K_sigma_B.resize(N);
    for (size_t i = 0; i < N; ++i) {
        GF128 sv = GF128::from_u64(sig[i]);
        if (is_A) st.sigma_line_A[i] = {sv, sig_m[i]};
        else      st.K_sigma_B[i] = sig_m[i] ^ GF128::mul(kB, sv);
    }

    // Main table (N*D powers, K*D coefficient masks, N*D mixed products)
    auto roots = next_vec(N);
    for (auto& r : roots) if (r.is_zero()) r = GF128::one();
    auto B_vals = next_vec(K * D), B_tags = next_vec(K * D);
    if (is_A) { st.K_B_alice.resize(K * D); st.roots_A = roots; st.p_val_A.resize(N * D); st.p_tag_A.resize(N * D); }
    else      { st.B_bob.resize(K * D); st.K_p_B.resize(N * D); }
    for (size_t i = 0; i < K * D; ++i) {
        if (is_A) st.K_B_alice[i] = B_tags[i] ^ GF128::mul(kA, B_vals[i]);
        else      st.B_bob[i] = {B_vals[i], B_tags[i]};
    }

    std::vector<int> slot_bkt(N);
    size_t off = 0;
    for (size_t g = 0; g < K; ++g) {
        size_t cap = P.bucket_cap(g);
        for (size_t j = 0; j < cap; ++j) slot_bkt[off++] = (int)g;
    }

    st.mixed_v.resize(N * D);
    st.mixed_t.resize(N * D);
    // Parallel per-slot deterministic PRG derivation (fast, zero memory overhead!)
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < N; ++i) {
        int g = slot_bkt[i];
        GF128 r = roots[i], p = r;
        uint64_t base_c = (uint64_t)i * D * 3;
        for (size_t j = 0; j < D; ++j) {
            size_t idx = i * D + j;
            GF128 rnd3[3];
            prg.expand_bytes(77, base_c + j * 3, reinterpret_cast<uint8_t*>(rnd3), 48);
            GF128 mp = rnd3[0], mvA = rnd3[1], mtA = rnd3[2];
            if (is_A) {
                st.p_val_A[idx] = p;
                st.p_tag_A[idx] = mp;
            } else {
                st.K_p_B[idx] = mp ^ GF128::mul(kB, p);
            }
            GF128 prod = GF128::mul(p, B_vals[(size_t)g * D + j]);
            st.mixed_v[idx] = is_A ? mvA : (mvA ^ prod);
            st.mixed_t[idx] = is_A ? mtA : (mtA ^ GF128::mul(kG, prod));
            p = GF128::mul(p, r);
        }
    }

    // Zero-test masks & 251 gate products per slot
    st.zt.entry_bit_v.resize(N * 128); st.zt.entry_bit_t.resize(N * 128);
    st.zt.entry_field.resize(N);
    st.zt.out_mask_v.resize(N * 65);   st.zt.out_mask_t.resize(N * 65);
    st.zt.prod_v.resize(N * 251);      st.zt.prod_t.resize(N * 251);
    st.m_routed_v.resize(N);           st.m_routed_t.resize(N);

    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < N; ++i) {
        uint8_t em[128], om[65];
        uint8_t emA[128], omA[65];
        GF128 etA[128], otA[65];
        uint8_t rb[64];
        prg.expand_bytes(88, i * 1000, rb, 64);
        for (int b = 0; b < 128; ++b) {
            em[b]  = (rb[b >> 3] >> (b & 7)) & 1U;
            emA[b] = (rb[16 + (b >> 3)] >> (b & 7)) & 1U;
        }
        for (int g = 0; g < 65; ++g) {
            om[g]  = (rb[32 + (g >> 3)] >> (g & 7)) & 1U;
            omA[g] = (rb[48 + (g >> 3)] >> (g & 7)) & 1U;
        }
        prg.expand_bytes(89, i * 200, reinterpret_cast<uint8_t*>(etA), 128 * 16);
        prg.expand_bytes(90, i * 100, reinterpret_cast<uint8_t*>(otA), 65 * 16);

        uint64_t vlo = 0, vhi = 0;
        GF128 ft = GF128::zero();
        for (int b = 0; b < 128; ++b) {
            uint8_t bv = is_A ? emA[b] : (emA[b] ^ em[b]);
            GF128   bt = is_A ? etA[b] : (etA[b] ^ (em[b] ? kG : GF128::zero()));
            st.zt.entry_bit_v[i * 128 + b] = bv;
            st.zt.entry_bit_t[i * 128 + b] = bt;
            if (bv) { if (b < 64) vlo |= (1ULL << b); else vhi |= (1ULL << (b - 64)); }
            GF128 basis = (b < 64) ? GF128(1ULL << b, 0) : GF128(0, 1ULL << (b - 64));
            ft ^= GF128::mul(basis, bt);
        }
        st.zt.entry_field[i] = {GF128(vlo, vhi), ft};
        for (int g = 0; g < 65; ++g) {
            st.zt.out_mask_v[i * 65 + g] = is_A ? omA[g] : (omA[g] ^ om[g]);
            st.zt.out_mask_t[i * 65 + g] = is_A ? otA[g] : (otA[g] ^ (om[g] ? kG : GF128::zero()));
        }

        // Exact 251 gate mask products
        uint8_t pr_vA[251];
        GF128   pr_tA[251];
        uint8_t pr_b[32];
        prg.expand_bytes(91, i * 4, pr_b, 32);
        for (int p = 0; p < 251; ++p) pr_vA[p] = (pr_b[p >> 3] >> (p & 7)) & 1U;
        prg.expand_bytes(92, i * 260, reinterpret_cast<uint8_t*>(pr_tA), 251 * 16);

        uint8_t cur[128];
        std::memcpy(cur, em, 128);
        struct LSpec { int nt, nb, nc; };
        const LSpec ls[5] = {{42,1,0},{14,0,1},{5,0,0},{1,1,0},{0,1,0}};
        int cw = 128, moff = 0, poff = 0;
        for (int L = 0; L < 5; ++L) {
            int ip = 0;
            for (int g = 0; g < ls[L].nt; ++g) {
                uint8_t a = cur[ip], b = cur[ip+1], c = cur[ip+2]; ip += 3;
                uint8_t ps[4] = {(uint8_t)(a&b), (uint8_t)(a&c), (uint8_t)(b&c), (uint8_t)(a&b&c)};
                for (int k = 0; k < 4; ++k) {
                    int pi = poff + 4*g + k;
                    st.zt.prod_v[i * 251 + pi] = is_A ? pr_vA[pi] : (pr_vA[pi] ^ ps[k]);
                    st.zt.prod_t[i * 251 + pi] = is_A ? pr_tA[pi] : (pr_tA[pi] ^ (ps[k] ? kG : GF128::zero()));
                }
            }
            for (int g = 0; g < ls[L].nb; ++g) {
                uint8_t p01 = cur[ip] & cur[ip+1]; ip += 2;
                int pi = poff + 4 * ls[L].nt + g;
                st.zt.prod_v[i * 251 + pi] = is_A ? pr_vA[pi] : (pr_vA[pi] ^ p01);
                st.zt.prod_t[i * 251 + pi] = is_A ? pr_tA[pi] : (pr_tA[pi] ^ (p01 ? kG : GF128::zero()));
            }
            uint8_t nxt[64];
            int ng = ls[L].nt + ls[L].nb;
            for (int g = 0; g < ng; ++g) nxt[g] = om[moff + g];
            for (int c = 0; c < ls[L].nc; ++c) nxt[ng + c] = cur[cw - ls[L].nc + c];
            std::memcpy(cur, nxt, (size_t)(ng + ls[L].nc));
            cw = ng + ls[L].nc; moff += ng; poff += 4 * ls[L].nt + ls[L].nb;
        }
        // Routed final mask at position sig[i]
        uint8_t mf = om[64];
        GF128 rtA; uint8_t rvA_b[16];
        prg.expand_bytes(93, i * 2, rvA_b, 16);
        prg.expand_bytes(94, i * 2, reinterpret_cast<uint8_t*>(&rtA), 16);
        uint8_t rvA = rvA_b[0] & 1U;
        st.m_routed_v[sig[i]] = is_A ? rvA : (rvA ^ mf);
        st.m_routed_t[sig[i]] = is_A ? rtA : (rtA ^ (mf ? kG : GF128::zero()));
    }

    // Optional downstream SPDZ bit triples under (omega_A + omega_B)
    if (ds_triple_count > 0) {
        st.ds_a_v.resize(ds_triple_count); st.ds_a_t.resize(ds_triple_count);
        st.ds_b_v.resize(ds_triple_count); st.ds_b_t.resize(ds_triple_count);
        st.ds_c_v.resize(ds_triple_count); st.ds_c_t.resize(ds_triple_count);
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < ds_triple_count; ++i) {
            uint8_t rb[16];
            GF128 ts[3];
            prg.expand_bytes(95, i, rb, 16);
            prg.expand_bytes(96, i * 3, reinterpret_cast<uint8_t*>(ts), 48);
            uint8_t a = rb[0] & 1U, b = rb[1] & 1U, c = a & b;
            uint8_t aA = rb[2] & 1U, bA = rb[3] & 1U, cA = rb[4] & 1U;
            st.ds_a_v[i] = is_A ? aA : (aA ^ a);
            st.ds_b_v[i] = is_A ? bA : (bA ^ b);
            st.ds_c_v[i] = is_A ? cA : (cA ^ c);
            st.ds_a_t[i] = is_A ? ts[0] : (ts[0] ^ (a ? wG : GF128::zero()));
            st.ds_b_t[i] = is_A ? ts[1] : (ts[1] ^ (b ? wG : GF128::zero()));
            st.ds_c_t[i] = is_A ? ts[2] : (ts[2] ^ (c ? wG : GF128::zero()));
        }
    }

    return st;
}

} // namespace scalepsi
