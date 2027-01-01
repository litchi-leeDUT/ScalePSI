#pragma once
#include "gf128.hpp"
#include "crypto.hpp"
#include "params.hpp"
#include <vector>
#include <cstdint>

namespace scalepsi {

// Holder line (owned by holder H): value mask a, tag m. Verifier holds K = m + k_V * a.
struct HLine {
    GF128 a;
    GF128 m;
};

// Authenticated additive secret share [v] under global key (k_A + k_B) or (omega_A + omega_B):
// Invariant: A.t ^ B.t == mul(k_A ^ k_B, A.v ^ B.v).
struct Share {
    GF128 v;
    GF128 t;
    inline Share operator^(const Share& o) const { return {v ^ o.v, t ^ o.t}; }
    inline Share& operator^=(const Share& o) { v ^= o.v; t ^= o.t; return *this; }
};

// Multiply share by public field scalar c
inline Share scale_share(const Share& s, GF128 c) {
    return {GF128::mul(s.v, c), GF128::mul(s.t, c)};
}

// Add public constant c to share (Alice adds c to value; both add my_key * c to tag)
inline Share add_public(const Share& s, GF128 c, char role, GF128 my_key) {
    return {role == 'A' ? (s.v ^ c) : s.v, s.t ^ GF128::mul(my_key, c)};
}

// Compact bit share (1-bit value + 128-bit MAC tag)
struct BitShare {
    uint8_t v; // 0 or 1
    GF128 t;
};

// Zero-test preprocessing for N slots:
// 5 gate layers: widths 43 (42 ternary + 1 binary), 14 (14 ternary, 1 carried),
// 5 (5 ternary), 2 (1 ternary + 1 binary), 1 (1 binary).
// Total: 62 ternary gates (4 bit-products each: ab, ac, bc, abc) + 3 binary gates (1 product each) = 251 products/slot.
// Total fresh output masks/slot = 43 + 14 + 5 + 2 + 1 = 65.
struct ZeroTestPrep {
    // Entry 128 bit-mask shares per slot: entry_bits[slot * 128 + b]
    // Plus their packed field combination: entry_field[slot] = sum_b 2^b * entry_bits[slot*128+b]
    std::vector<uint8_t> entry_bit_v; // N * 128
    std::vector<GF128>   entry_bit_t; // N * 128
    std::vector<Share>   entry_field; // N

    // 65 fresh output bit masks per slot: out_mask_v/t[slot * 65 + g]
    std::vector<uint8_t> out_mask_v; // N * 65
    std::vector<GF128>   out_mask_t; // N * 65

    // 251 precomputed gate mask products per slot: prod_v/t[slot * 251 + p]
    std::vector<uint8_t> prod_v; // N * 251
    std::vector<GF128>   prod_t; // N * 251
};

// Complete state produced by offline preprocessing (Stages 1-3) and consumed online (Stages 4-8)
struct OfflineState {
    Params P;
    char role = 'A';
    Digest sid{};

    // Internal and output MAC key shares
    GF128 k_self{};     // k_A for Alice, k_B for Bob
    GF128 omega_self{}; // omega_A for Alice, omega_B for Bob

    // Stage 4: Input masks (low 127 bits)
    // Owner holds HLine; peer holds verifier column K
    std::vector<HLine> q_self;       // n (Alice: q_A, Bob: q_B)
    std::vector<GF128> K_q_peer;     // n (verifier column for peer's input mask)
    // Alice's input mask copied to output domain (omega_A + omega_B)
    std::vector<Share> q_A_out;      // n

    // Stage 5: Hash + bucket-index masks (kernel + 2*bkt_bits bit lines)
    // Owner holds (a_h, m_h), (a_lo, m_lo), (a_hi, m_hi) where a_lo = low bkt_bits of a_h, a_hi = next bkt_bits
    std::vector<HLine> h_self, lo_self, hi_self;     // N for Alice, n for Bob
    std::vector<GF128> K_h_peer, K_lo_peer, K_hi_peer; // n for Alice, N for Bob

    // Witness & endpoint masks for Stage 5 & 6
    std::vector<HLine> w_self;       // N for Alice, n for Bob
    std::vector<GF128> K_w_peer;     // n for Alice, N for Bob
    std::array<HLine, 2> Q_self{};
    std::array<GF128, 2> K_Q_peer{};

    // Block-32 intermediate endpoint masks for Alice (N/32) & Bob (n/32)
    std::vector<HLine> den_self, sum_self, wgt_self;
    std::vector<GF128> K_den_peer, K_sum_peer, K_wgt_peer;
    // Product test endpoints:
    // Alice: routing.left (N/32), routing.right (N/32)
    // Bob: roots.left (K/32), roots.right (2n/32)
    std::vector<HLine> prod_l_self, prod_r_self;
    std::vector<GF128> K_prod_l_peer, K_prod_r_peer;
    // Degree-34 proof masks (33 masks each for Alice.response, Bob.response, Return.response)
    std::array<HLine, 33> proof_self{};
    std::array<GF128, 33> K_proof_peer{};
    std::array<HLine, 33> ret_proof_A{}; // Alice holds, Bob verifies (K_ret_proof_A)
    std::array<GF128, 33> K_ret_proof_A{};

    // Main evaluation table (Stage 3 -> Stage 5):
    // Alice holds nonzero roots r[i] (i < N), powers p[i*D + (j-1)] = r_i^j and tags m_p[i*D + (j-1)]
    // Bob holds verifier columns K_p[i*D + (j-1)] and coefficient masks B[g*D + (j-1)] (HLine)
    // Alice holds verifier columns K_B[g*D + (j-1)]
    // Both hold SPDZ shares of mixed products: mixed_v[i*D + (j-1)], mixed_t[i*D + (j-1)]
    std::vector<GF128> roots_A;        // N (Alice only)
    std::vector<GF128> p_val_A;        // N*D (Alice only: r_i^j)
    std::vector<GF128> p_tag_A;        // N*D (Alice: m_{p_{ij}})
    std::vector<GF128> K_p_B;          // N*D (Bob: K_{p_{ij}} = m_p + k_B * p_val)
    std::vector<HLine> B_bob;          // K*D (Bob only)
    std::vector<GF128> K_B_alice;      // K*D (Alice only)
    std::vector<GF128> mixed_v;        // N*D (both: SPDZ value share of p_{ij} * B_{g_i j})
    std::vector<GF128> mixed_t;        // N*D (both: SPDZ tag share of p_{ij} * B_{g_i j})

    // Stage 7: Full-field zero test preprocessing
    ZeroTestPrep zt;

    // Stage 8: Private permutation sigma & return preprocessing
    std::vector<uint32_t> sigma_A;       // N (Alice only: uniform perm of [0, N))
    std::vector<HLine> sigma_line_A;     // N (Alice: authenticated sigma(i))
    std::vector<GF128> K_sigma_B;        // N (Bob: verifier column for sigma(i))
    std::vector<HLine> flag_line_A;      // N (Alice: mask for private return bits b_j)
    std::vector<GF128> K_flag_B;         // N (Bob: verifier column for b_j)
    std::vector<HLine> ret_l_A, ret_r_A; // N/32 (Alice: returnCheck endpoints)
    std::vector<GF128> K_ret_l_B, K_ret_r_B; // N/32 (Bob: verifier columns)

    // Forward-routed final zero-test mask: m_routed[sigma(i)] = zt.out_mask[i*65 + 64]
    std::vector<uint8_t> m_routed_v;     // N
    std::vector<GF128>   m_routed_t;     // N

    // Final bit masks b_i^* (internal domain & output domain) and output product [q_i * b_i^*]
    std::vector<uint8_t> b_star_v;       // n (same bit share in both domains)
    std::vector<GF128>   b_star_t_int;   // n (internal MAC tag)
    std::vector<GF128>   b_star_t_out;   // n (output MAC tag)
    std::vector<Share>   qb_out;         // n (output-domain SPDZ share of q_i * b_i^*)

    // Optional SPDZ bit triples under (omega_A + omega_B) for downstream authenticated circuits
    // (a, b, c=a&b) stored compactly
    std::vector<uint8_t> ds_a_v, ds_b_v, ds_c_v;
    std::vector<GF128>   ds_a_t, ds_b_t, ds_c_t;
};

// Fault injection targets for Exp 7 (Malicious Abort Verification)
enum class FaultKind {
    None = 0,
    RegAudit,
    WindowFold,
    WindowTrial,
    Restriction,
    MainLeftSeal,
    PowerChain,
    AliceInputProof,
    BobRootProof,
    ZeroTestMac,
    ReturnProof,
    RefreshOpen
};

inline FaultKind parse_fault(const std::string& s) {
    if (s.empty() || s == "none") return FaultKind::None;
    if (s == "reg_audit") return FaultKind::RegAudit;
    if (s == "window_fold") return FaultKind::WindowFold;
    if (s == "window_trial") return FaultKind::WindowTrial;
    if (s == "restriction") return FaultKind::Restriction;
    if (s == "main_left_seal") return FaultKind::MainLeftSeal;
    if (s == "power_chain") return FaultKind::PowerChain;
    if (s == "alice_proof") return FaultKind::AliceInputProof;
    if (s == "bob_proof") return FaultKind::BobRootProof;
    if (s == "zerotest_mac") return FaultKind::ZeroTestMac;
    if (s == "return_proof") return FaultKind::ReturnProof;
    if (s == "refresh_open") return FaultKind::RefreshOpen;
    throw std::runtime_error("Unknown fault: " + s);
}

inline std::string fault_name(FaultKind f) {
    switch (f) {
        case FaultKind::None: return "none";
        case FaultKind::RegAudit: return "reg_audit";
        case FaultKind::WindowFold: return "window_fold";
        case FaultKind::WindowTrial: return "window_trial";
        case FaultKind::Restriction: return "restriction";
        case FaultKind::MainLeftSeal: return "main_left_seal";
        case FaultKind::PowerChain: return "power_chain";
        case FaultKind::AliceInputProof: return "alice_proof";
        case FaultKind::BobRootProof: return "bob_proof";
        case FaultKind::ZeroTestMac: return "zerotest_mac";
        case FaultKind::ReturnProof: return "return_proof";
        case FaultKind::RefreshOpen: return "refresh_open";
    }
    return "unknown";
}

} // namespace scalepsi
