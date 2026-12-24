#pragma once
#include <vector>
#include <queue>
#include <cstdint>
#include <stdexcept>
#include <algorithm>
#include <cassert>

namespace scalepsi {

// Exact maximum bipartite matching (Hopcroft-Karp / Dinic with bucket capacities)
// Left nodes: 0..n-1 (Alice's keys)
// Right buckets: 0..K-1, with capacities cap[g] = (g < N - K*(N/K)) ? (N/K + 1) : (N/K)
// Returns slot assignment slot_of_key[i] in [0, N) and key_of_slot[s] in [0, n) or -1 if padding.
struct PlacementResult {
    std::vector<int> key_of_slot; // length N, -1 for padding
    std::vector<int> slot_bucket; // length N, bucket g_i of slot i
    std::vector<int> pi;          // bijection [0..N) -> [0..N), where >= n are padding indices
};

inline PlacementResult cuckoo_match(
    size_t n, size_t K, size_t N,
    const std::vector<uint32_t>& left_bkt,
    const std::vector<uint32_t>& right_bkt)
{
    assert(left_bkt.size() == n && right_bkt.size() == n);
    size_t base_cap = N / K;
    size_t extra = N % K;
    std::vector<size_t> cap(K), bkt_off(K + 1, 0);
    for (size_t g = 0; g < K; ++g) {
        cap[g] = base_cap + (g < extra ? 1 : 0);
        bkt_off[g + 1] = bkt_off[g] + cap[g];
    }
    assert(bkt_off[K] == N);

    // Dinic max-flow on unit-capacity edges from S -> keys -> buckets -> T
    // Even faster: specialized layered BFS/DFS directly on (n keys, K buckets with cap[g])
    std::vector<int> match_key(n, -1); // bucket assigned to key i
    std::vector<std::vector<int>> bkt_keys(K);
    for (size_t g = 0; g < K; ++g) bkt_keys[g].reserve(cap[g] + 1);

    // Greedy initial matching
    size_t matched = 0;
    for (size_t i = 0; i < n; ++i) {
        uint32_t l = left_bkt[i], r = right_bkt[i];
        if (bkt_keys[l].size() < cap[l]) {
            match_key[i] = (int)l;
            bkt_keys[l].push_back((int)i);
            matched++;
        } else if (bkt_keys[r].size() < cap[r]) {
            match_key[i] = (int)r;
            bkt_keys[r].push_back((int)i);
            matched++;
        }
    }

    // Augment remaining keys via Hopcroft-Karp style BFS + DFS
    std::vector<int> dist_bkt(K);
    std::vector<int> ptr_bkt(K);
    while (matched < n) {
        // BFS from free buckets (those with size < cap) backwards to keys?
        // Actually BFS from unmatched keys to free buckets!
        std::vector<int> dist_key(n, -1);
        std::fill(dist_bkt.begin(), dist_bkt.end(), -1);
        std::queue<int> q;
        for (size_t i = 0; i < n; ++i) {
            if (match_key[i] == -1) {
                dist_key[i] = 0;
                q.push((int)i);
            }
        }
        bool found_free = false;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            int cand[2] = {(int)left_bkt[u], (int)right_bkt[u]};
            for (int c = 0; c < 2; ++c) {
                int g = cand[c];
                if (dist_bkt[g] == -1) {
                    dist_bkt[g] = dist_key[u] + 1;
                    if (bkt_keys[g].size() < cap[g]) {
                        found_free = true;
                    } else {
                        for (int v : bkt_keys[g]) {
                            if (dist_key[v] == -1) {
                                dist_key[v] = dist_bkt[g] + 1;
                                q.push(v);
                            }
                        }
                    }
                }
            }
        }
        if (!found_free) throw std::runtime_error("Cuckoo placement infeasible (bucket overflow)");

        std::fill(ptr_bkt.begin(), ptr_bkt.end(), 0);
        auto dfs = [&](auto&& self, int u) -> bool {
            int cand[2] = {(int)left_bkt[u], (int)right_bkt[u]};
            for (int c = 0; c < 2; ++c) {
                int g = cand[c];
                if (dist_bkt[g] != dist_key[u] + 1) continue;
                if (bkt_keys[g].size() < cap[g]) {
                    match_key[u] = g;
                    bkt_keys[g].push_back(u);
                    return true;
                }
                while (ptr_bkt[g] < (int)bkt_keys[g].size()) {
                    int idx = ptr_bkt[g]++;
                    int v = bkt_keys[g][idx];
                    if (dist_key[v] == dist_bkt[g] + 1 && self(self, v)) {
                        bkt_keys[g][idx] = u;
                        match_key[u] = g;
                        return true;
                    }
                }
            }
            dist_key[u] = -1;
            return false;
        };

        size_t aug = 0;
        for (size_t i = 0; i < n; ++i) {
            if (match_key[i] == -1 && dfs(dfs, (int)i)) {
                matched++;
                aug++;
            }
        }
        if (aug == 0) throw std::runtime_error("Cuckoo matching stalled");
    }

    PlacementResult res;
    res.key_of_slot.assign(N, -1);
    res.slot_bucket.resize(N);
    res.pi.resize(N);
    int pad_idx = (int)n;
    for (size_t g = 0; g < K; ++g) {
        size_t off = bkt_off[g];
        for (size_t j = 0; j < cap[g]; ++j) {
            size_t slot = off + j;
            res.slot_bucket[slot] = (int)g;
            if (j < bkt_keys[g].size()) {
                res.key_of_slot[slot] = bkt_keys[g][j];
                res.pi[slot] = bkt_keys[g][j];
            } else {
                res.key_of_slot[slot] = -1;
                res.pi[slot] = pad_idx++;
            }
        }
    }
    return res;
}

// Bit-pack permutation tau of length N using `bits` bits per entry (matches field02.cjs)
inline std::vector<uint8_t> pack_tau(const std::vector<uint32_t>& tau, int bits) {
    size_t total_bits = tau.size() * (size_t)bits;
    std::vector<uint8_t> out((total_bits + 7) / 8, 0);
    size_t pos = 0;
    for (uint32_t x : tau) {
        for (int j = 0; j < bits; ++j, ++pos) {
            if ((x >> j) & 1U) out[pos >> 3] |= (uint8_t)(1U << (pos & 7));
        }
    }
    return out;
}

inline std::vector<uint32_t> unpack_tau(const std::vector<uint8_t>& buf, size_t N, int bits) {
    std::vector<uint32_t> tau(N, 0);
    size_t pos = 0;
    for (size_t i = 0; i < N; ++i) {
        uint32_t x = 0;
        for (int j = 0; j < bits; ++j, ++pos) {
            x |= (uint32_t)((buf[pos >> 3] >> (pos & 7)) & 1U) << j;
        }
        if (x >= N) throw std::runtime_error("unpack_tau out of range");
        tau[i] = x;
    }
    return tau;
}

// Exact Waksman/Benes network for W = 2^k wires (2k - 1 stages, each stage has W/2 switches).
// Stride at stage s (0 <= s < 2k-1) is 2^{min(s, 2k-2-s)} (Wait: standard butterfly-stride
// matches paper Sec 5.2: "2n wires and 33 stages with strides 2^{min(j, 32-j)}" for W=2^17!).
// Note: for outer stage s=0 with stride 1 (pairs (2i, 2i+1)) and inner strides doubling up to W/2,
// Wait: let's route with exact standard Benes recursion where outer stage pairs (x, x ^ stride):
// stride(s) = 1 << min(s, stages - 1 - s) means stage 0 pairs (0,1),(2,3)... (stride 1),
// stage 1 pairs (0,2),(1,3)... (stride 2), ..., middle stage pairs (i, i + W/2)!
// Notice that in this stride order, the recursive decomposition splits into EVEN and ODD indices
// at stride 1: sub-perm 0 acts on even wires {0,2,4,...}, sub-perm 1 on odd wires {1,3,5,...}!
struct BenesNetwork {
    size_t W;      // power of 2 = 2*n
    int k;         // log2(W)
    int stages;    // 2*k - 1
    // switches[s][p] = 0 or 1 for stage s, pair index p in [0, W/2)
    // At stage s with stride = 1 << min(s, stages - 1 - s):
    // Pair p corresponds to wire a = ((p >> bit) << (bit + 1)) | (p & (stride - 1)), b = a | stride.
    std::vector<std::vector<uint8_t>> sw;

    BenesNetwork(size_t wires) : W(wires) {
        k = 0;
        while ((1ULL << k) < W) k++;
        assert((1ULL << k) == W);
        stages = 2 * k - 1;
        sw.assign(stages, std::vector<uint8_t>(W / 2, 0));
    }

    // Route permutation perm: input wire i moves to output wire perm[i]
    // i.e., out[perm[i]] = in[i] (or equivalently apply forward gives out[j] = in[inv_perm[j]]).
    // Let's fix convention: apply_forward(arr) puts arr[i] at position sigma[i], i.e., out[sigma[i]] = arr[i].
    void route(const std::vector<uint32_t>& sigma) {
        assert(sigma.size() == W);
        std::vector<uint32_t> wires(W);
        for (size_t i = 0; i < W; ++i) wires[i] = (uint32_t)i;
        route_rec(0, 0, W, sigma, wires);
    }

    // Apply forward: if sw[s][p] == 1, swap pair (a, b)
    template <typename T>
    void apply_forward(std::vector<T>& arr) const {
        assert(arr.size() == W);
        for (int s = 0; s < stages; ++s) {
            int bit = std::min(s, stages - 1 - s);
            size_t stride = 1ULL << bit;
            size_t mask = stride - 1;
            for (size_t p = 0; p < W / 2; ++p) {
                if (sw[s][p]) {
                    size_t a = ((p >> bit) << (bit + 1)) | (p & mask);
                    std::swap(arr[a], arr[a | stride]);
                }
            }
        }
    }

    // Apply reverse (stages from stages-1 down to 0)
    template <typename T>
    void apply_reverse(std::vector<T>& arr) const {
        assert(arr.size() == W);
        for (int s = stages - 1; s >= 0; --s) {
            int bit = std::min(s, stages - 1 - s);
            size_t stride = 1ULL << bit;
            size_t mask = stride - 1;
            for (size_t p = 0; p < W / 2; ++p) {
                if (sw[s][p]) {
                    size_t a = ((p >> bit) << (bit + 1)) | (p & mask);
                    std::swap(arr[a], arr[a | stride]);
                }
            }
        }
    }

private:
    // Recursive Benes routing using 2-coloring of bipartite multigraph at bit level `bit`
    // `sub_sigma` maps local index i in [0, m) to local target index in [0, m)
    // `phys_wires[i]` gives the global wire index for local index i
    void route_rec(int bit, int stage_l, size_t m,
                   const std::vector<uint32_t>& sub_sigma,
                   const std::vector<uint32_t>& phys_wires) {
        size_t half = m / 2;
        int stage_r = stages - 1 - stage_l;
        if (m == 2) {
            // Single middle switch at stage_l == stage_r
            uint32_t a = phys_wires[0];
            size_t stride = 1ULL << bit;
            size_t mask = stride - 1;
            size_t p = ((a >> (bit + 1)) << bit) | (a & mask);
            sw[stage_l][p] = (sub_sigma[0] == 1) ? 1 : 0;
            return;
        }

        // Pair inputs (2i, 2i+1) and outputs (2j, 2j+1).
        // Each input i in [0, m) goes to output sub_sigma[i].
        // We assign each input i a color c[i] in {0, 1} (which subnetwork: 0 = even/low, 1 = odd/high)
        // such that:
        //   c[2u] != c[2u+1]  (input switch constraint)
        //   c[inv[2v]] != c[inv[2v+1]] (output switch constraint)
        std::vector<uint32_t> inv_sig(m);
        for (size_t i = 0; i < m; ++i) inv_sig[sub_sigma[i]] = (uint32_t)i;

        std::vector<int8_t> color(m, -1);
        for (size_t start = 0; start < m; ++start) {
            if (color[start] != -1) continue;
            uint32_t cur = (uint32_t)start;
            int8_t col = 0;
            while (color[cur] == -1) {
                color[cur] = col;
                uint32_t mate_in = cur ^ 1U;
                color[mate_in] = col ^ 1;
                uint32_t out_pos = sub_sigma[mate_in];
                uint32_t out_mate = out_pos ^ 1U;
                cur = inv_sig[out_mate];
            }
        }

        size_t stride = 1ULL << bit;
        size_t mask = stride - 1;
        auto pair_index = [&](uint32_t wire_a) -> size_t {
            return ((wire_a >> (bit + 1)) << bit) | (wire_a & mask);
        };

        std::vector<uint32_t> sig0(half), sig1(half);
        std::vector<uint32_t> w0(half), w1(half);

        // Input switches at stage_l
        for (size_t u = 0; u < half; ++u) {
            uint32_t i0 = (uint32_t)(2 * u), i1 = (uint32_t)(2 * u + 1);
            // If color[i0] == 0, keep (sw=0); if color[i0] == 1, swap (sw=1)
            uint8_t s_in = (uint8_t)color[i0];
            sw[stage_l][pair_index(phys_wires[i0])] = s_in;
            w0[u] = phys_wires[i0]; // wire with bit=0 goes to subnetwork 0
            w1[u] = phys_wires[i1]; // wire with bit=1 goes to subnetwork 1
            uint32_t in_for_0 = s_in ? i1 : i0;
            uint32_t in_for_1 = s_in ? i0 : i1;
            sig0[u] = sub_sigma[in_for_0] >> 1;
            sig1[u] = sub_sigma[in_for_1] >> 1;
        }
        // Output switches at stage_r
        for (size_t v = 0; v < half; ++v) {
            uint32_t o0 = (uint32_t)(2 * v);
            // Input reaching o0 has color[inv_sig[o0]]:
            // if 0, it arrives on wire o0 (bit=0), so s_out = 0;
            // if 1, it arrives on wire o1 (bit=1), so s_out = 1 to swap to o0!
            uint8_t s_out = (uint8_t)color[inv_sig[o0]];
            sw[stage_r][pair_index(phys_wires[o0])] = s_out;
        }

        route_rec(bit + 1, stage_l + 1, half, sig0, w0);
        route_rec(bit + 1, stage_l + 1, half, sig1, w1);
    }
};

} // namespace scalepsi
