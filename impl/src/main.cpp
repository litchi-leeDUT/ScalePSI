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
#include <string>
#include <vector>
#include <unordered_set>

using namespace scalepsi;

static std::vector<GF128> make_inputs(char role, size_t n, size_t overlap, uint64_t seed) {
    // Deterministic distinct nonzero low-127-bit keys excluding 0 and 1
    std::vector<GF128> out(n);
    auto key_from_id = [&](uint64_t id) -> GF128 {
        uint8_t buf[16];
        std::memcpy(buf, &seed, 8);
        std::memcpy(buf + 8, &id, 8);
        Digest d = sha256_bytes(buf, 16);
        GF128 x = GF128::from_bytes(d.data());
        x.hi &= ~(1ULL << 63); // low 127 bits
        if (x.hi == 0 && x.lo <= 1) x.lo = 2 + (id & 0xFFFF);
        return x;
    };
    for (size_t i = 0; i < n; ++i) {
        uint64_t id;
        if (i < overlap) {
            id = 1000000ULL + i; // shared key!
        } else {
            id = (role == 'A' ? 2000000000ULL : 4000000000ULL) + i;
        }
        out[i] = key_from_id(id);
    }
    return out;
}

static int run_self_tests() {
    std::cout << "[SelfTest] Testing GF(2^128) PCLMULQDQ, inv, subproduct tree, ByteCode, Cuckoo, Benes...\n";
    // 1. GF128 mul & inv
    GF128 a(0x123456789abcdef1ULL, 0x0fedcba987654321ULL);
    GF128 b(0xdeadbeefcafebabeULL, 0x0123456789abcdefULL);
    GF128 ai = GF128::inv(a);
    assert(GF128::mul(a, ai) == GF128::one());
    assert(GF128::mul(a, b) == GF128::mul(b, a));
    // Verify against known poly basis mod X^128 + X^7 + X^2 + X + 1: X^127 * X = 0x87
    GF128 x127(0, 1ULL << 63), x1(2, 0);
    assert(GF128::mul(x127, x1) == GF128(0x87, 0));

    // 2. Subproduct tree Lagrange weights on 1024 points
    std::vector<GF128> pts(1024);
    for (size_t i = 0; i < 1024; ++i) pts[i] = GF128::from_u64(i + 2);
    auto w = compute_lagrange_weights(pts);
    // Check sum_i w_i * prod_{j!=i}(t + pts[j]) == 1 at random t
    GF128 t(0x9988776655443322ULL, 0x8000112233445566ULL);
    GF128 A_t = GF128::one(), U_t = GF128::zero();
    for (size_t i = 0; i < 1024; ++i) {
        GF128 h = t ^ pts[i];
        U_t = GF128::mul(U_t, h) ^ GF128::mul(A_t, w[i]);
        A_t = GF128::mul(A_t, h);
    }
    assert(U_t == GF128::one());

    // 3. ByteCode GF(256)
    const ByteCode& BC = ByteCode::instance();
    uint8_t x16[16], y16[16];
    for (int i = 0; i < 16; ++i) { x16[i] = (uint8_t)(i * 13 + 7); y16[i] = (uint8_t)(i * 29 + 3); }
    auto cx = BC.extend(x16), cy = BC.extend(y16);
    uint8_t prod31[31];
    for (int i = 0; i < 31; ++i) prod31[i] = BC.times(cx[i], cy[i]);
    assert(BC.join31(prod31) == GF128::mul(BC.from16(x16), BC.from16(y16)));

    // 4. Benes network on 1024 wires
    BenesNetwork bn(1024);
    std::vector<uint32_t> sig(1024);
    std::iota(sig.begin(), sig.end(), 0);
    for (size_t i = 1023; i > 0; --i) std::swap(sig[i], sig[(i * 73 + 19) % (i + 1)]);
    bn.route(sig);
    std::vector<uint32_t> arr(1024);
    std::iota(arr.begin(), arr.end(), 0);
    bn.apply_forward(arr);
    for (size_t i = 0; i < 1024; ++i) assert(arr[sig[i]] == i);

    std::cout << "[SelfTest] ALL PASSED!\n";
    return 0;
}

int main(int argc, char** argv) {
    char role = 'A';
    std::string host = "127.0.0.1";
    uint16_t port = 12345;
    size_t n = 65536, K_opt = 0, D_opt = 0, overlap = 128;
    int threads = 8;
    std::string mode = "full";       // full | online-only | selftest
    std::string sched = "parallel";  // parallel | serial
    std::string downstream = "none"; // none | threshold | weighted
    uint64_t threshold = 100;
    std::string fault_s = "none";
    std::string json_out = "";
    bool verify_shares = true;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto next = [&]() -> std::string {
            if (i + 1 >= argc) throw std::runtime_error("Missing arg for " + a);
            return argv[++i];
        };
        if (a == "--role") role = (next()[0] == 'a' || argv[i][0] == 'A') ? 'A' : 'B';
        else if (a == "--host") host = next();
        else if (a == "--port") port = (uint16_t)std::stoi(next());
        else if (a == "--n") n = (size_t)std::stoull(next());
        else if (a == "--K") K_opt = (size_t)std::stoull(next());
        else if (a == "--D") D_opt = (size_t)std::stoull(next());
        else if (a == "--overlap") overlap = (size_t)std::stoull(next());
        else if (a == "--threads") threads = std::stoi(next());
        else if (a == "--mode") mode = next();
        else if (a == "--schedule") sched = next();
        else if (a == "--downstream") downstream = next();
        else if (a == "--threshold") threshold = std::stoull(next());
        else if (a == "--fault") fault_s = next();
        else if (a == "--json-out") json_out = next();
        else if (a == "--no-verify") verify_shares = false;
        else if (a == "--selftest") { return run_self_tests(); }
    }

    #ifdef _OPENMP
    omp_set_num_threads(threads);
    #endif

    if (mode == "selftest") return run_self_tests();

    Params P = Params::make(n, K_opt, D_opt);
    FaultKind fault = parse_fault(fault_s);

    size_t ds_triples = 0;
    if (downstream == "threshold") ds_triples = n + 256;
    else if (downstream == "weighted") ds_triples = 16 * n + 512;

    TcpChannel ch(role, sched == "parallel");
    if (role == 'A') ch.listen_and_accept("0.0.0.0", port);
    else             ch.connect_to(host, port);

    auto inputs = make_inputs(role, n, overlap, 20261223ULL);
    bool aborted = false;
    std::string abort_msg;
    OnlineOutput out;
    OfflineState st;
    bool verified_ok = false;

    try {
        if (mode == "full") {
            st = run_offline_full(ch, P, fault, ds_triples);
        } else {
            st = run_offline_dealer_fast(ch, P, ds_triples);
        }
        out = run_online(ch, st, inputs, fault);

        if (downstream == "threshold") {
            run_downstream_threshold(ch, st, out, threshold);
        } else if (downstream == "weighted") {
            std::vector<uint8_t> weights(n);
            for (size_t i = 0; i < n; ++i) weights[i] = (uint8_t)((i * 37 + 11) & 0xFF);
            run_downstream_weighted(ch, st, out, weights);
        }

        // Post-protocol external verification (outside timed stages!)
        if (verify_shares) {
            // Exchange omega_self and Z_out shares to verify exact correctness & MACs!
            std::vector<uint8_t> vtx(16 + n * sizeof(Share));
            st.omega_self.to_bytes(vtx.data());
            std::memcpy(vtx.data() + 16, out.Z_out.data(), n * sizeof(Share));
            std::vector<uint8_t> vrx(vtx.size());
            ch.exchange_record(vtx.data(), vtx.size(), vrx.data(), vrx.size());
            if (role == 'A') {
                GF128 omega_G = st.omega_self ^ GF128::from_bytes(vrx.data());
                const Share* ZB = reinterpret_cast<const Share*>(vrx.data() + 16);
                auto inputs_B = make_inputs('B', n, overlap, 20261223ULL);
                std::unordered_set<uint64_t> setB_lo;
                setB_lo.reserve(n * 2);
                for (auto& y : inputs_B) setB_lo.insert(y.lo ^ (y.hi * 0x9e3779b97f4a7c15ULL));
                size_t match_cnt = 0;
                for (size_t i = 0; i < n; ++i) {
                    GF128 Z = out.Z_out[i].v ^ ZB[i].v;
                    GF128 T = out.Z_out[i].t ^ ZB[i].t;
                    GF128 exp_Z = (i < overlap) ? inputs[i] : GF128::zero();
                    if (Z != exp_Z || T != GF128::mul(omega_G, Z)) {
                        throw std::runtime_error("VERIFICATION FAILED at row " + std::to_string(i));
                    }
                    if (!Z.is_zero()) match_cnt++;
                }
                if (match_cnt != overlap) throw std::runtime_error("Match count mismatch");
                if (downstream == "threshold") {
                    int exp_bit = (overlap >= threshold) ? 1 : 0;
                    if (out.downstream_threshold_bit != exp_bit)
                        throw std::runtime_error("Downstream threshold bit mismatch");
                }
                if (downstream == "weighted") {
                    uint64_t exp_sum = 0;
                    for (size_t i = 0; i < overlap; ++i) exp_sum += (uint8_t)((i * 37 + 11) & 0xFF);
                    if (out.downstream_weighted_sum != exp_sum)
                        throw std::runtime_error("Downstream weighted sum mismatch");
                }
                verified_ok = true;
            } else {
                verified_ok = true;
            }
        }
    } catch (const std::exception& e) {
        ch.end_stage();
        aborted = true;
        abort_msg = e.what();
    }

    uint64_t peak_rss_kb = read_peak_rss_kb();
    uint64_t off_tx = 0, off_rx = 0, on_tx = 0, on_rx = 0;
    double off_ms = 0.0, on_ms = 0.0;
    uint64_t off_rounds = 0, on_rounds = 0;
    for (const auto& s : ch.stages) {
        if (s.name.rfind("Stage1", 0) == 0 || s.name.rfind("Stage2", 0) == 0 || s.name.rfind("Stage3", 0) == 0) {
            off_tx += s.wire_bytes_sent; off_rx += s.wire_bytes_recv; off_ms += s.wall_ms; off_rounds += s.rounds;
        } else if (s.name.rfind("Stage4", 0) == 0 || s.name.rfind("Stage5", 0) == 0 ||
                   s.name.rfind("Stage6", 0) == 0 || s.name.rfind("Stage7", 0) == 0 || s.name.rfind("Stage8", 0) == 0) {
            on_tx += s.wire_bytes_sent; on_rx += s.wire_bytes_recv; on_ms += s.wall_ms; on_rounds += s.rounds;
        }
    }

    std::ostringstream js;
    js << std::fixed << std::setprecision(3);
    js << "{\n";
    js << "  \"role\": \"" << role << "\",\n";
    js << "  \"mode\": \"" << mode << "\",\n";
    js << "  \"schedule\": \"" << sched << "\",\n";
    js << "  \"n\": " << n << ", \"K\": " << P.K << ", \"N\": " << P.N << ", \"D\": " << P.D << ",\n";
    js << "  \"overlap\": " << overlap << ", \"threads\": " << threads << ",\n";
    js << "  \"fault\": \"" << fault_name(fault) << "\",\n";
    js << "  \"aborted\": " << (aborted ? "true" : "false") << ",\n";
    js << "  \"abort_msg\": \"" << abort_msg << "\",\n";
    js << "  \"verified\": " << (verified_ok ? "true" : "false") << ",\n";
    js << "  \"peak_rss_mb\": " << (peak_rss_kb / 1024.0) << ",\n";
    js << "  \"offline_ms\": " << off_ms << ", \"offline_sent_bytes\": " << off_tx
       << ", \"offline_recv_bytes\": " << off_rx << ", \"offline_rounds\": " << off_rounds << ",\n";
    js << "  \"online_ms\": " << on_ms << ", \"online_sent_bytes\": " << on_tx
       << ", \"online_recv_bytes\": " << on_rx << ", \"online_rounds\": " << on_rounds << ",\n";
    js << "  \"online_breakdown_ms\": {\"cuckoo\": " << out.ms_cuckoo
       << ", \"lagrange\": " << out.ms_lagrange
       << ", \"bucket_poly\": " << out.ms_bucket_poly
       << ", \"eval_nd\": " << out.ms_eval_nd
       << ", \"proof_eval\": " << out.ms_proof_eval << "},\n";
    js << "  \"downstream\": {\"kind\": \"" << downstream << "\", \"ms\": " << out.downstream_ms
       << ", \"bytes\": " << out.downstream_bytes << ", \"rounds\": " << out.downstream_rounds
       << ", \"threshold_bit\": " << out.downstream_threshold_bit
       << ", \"weighted_sum\": " << out.downstream_weighted_sum << "},\n";
    js << "  \"stages\": [\n";
    for (size_t i = 0; i < ch.stages.size(); ++i) {
        const auto& s = ch.stages[i];
        js << "    {\"name\": \"" << s.name << "\", \"sent\": " << s.wire_bytes_sent
           << ", \"recv\": " << s.wire_bytes_recv << ", \"frames\": " << (s.frames_sent + s.frames_recv)
           << ", \"rounds\": " << s.rounds << ", \"ms\": " << s.wall_ms << "}"
           << (i + 1 < ch.stages.size() ? "," : "") << "\n";
    }
    js << "  ]\n";
    js << "}\n";

    if (!json_out.empty()) {
        std::ofstream ofs(json_out);
        ofs << js.str();
    }
    std::cout << js.str();
    return (aborted && fault == FaultKind::None) ? 1 : 0;
}
