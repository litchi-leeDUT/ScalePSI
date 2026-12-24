#pragma once
#include <cstdint>
#include <cstring>
#include <vector>
#include <array>
#include <cassert>
#include <stdexcept>
#include <algorithm>
#include <immintrin.h>
#ifdef _OPENMP
#include <omp.h>
#endif

namespace scalepsi {

// Element of GF(2^128) in polynomial basis modulo X^128 + X^7 + X^2 + X + 1.
// Little-endian representation: lo = bits [0..63], hi = bits [64..127].
struct alignas(16) GF128 {
    uint64_t lo;
    uint64_t hi;

    constexpr GF128() : lo(0), hi(0) {}
    constexpr GF128(uint64_t l, uint64_t h = 0) : lo(l), hi(h) {}

    static inline GF128 zero() { return GF128(0, 0); }
    static inline GF128 one() { return GF128(1, 0); }
    static inline GF128 from_u64(uint64_t x) { return GF128(x, 0); }
    static inline GF128 from_bytes(const uint8_t* p) {
        GF128 r;
        std::memcpy(&r.lo, p, 8);
        std::memcpy(&r.hi, p + 8, 8);
        return r;
    }
    inline void to_bytes(uint8_t* p) const {
        std::memcpy(p, &lo, 8);
        std::memcpy(p + 8, &hi, 8);
    }

    inline bool is_zero() const { return (lo | hi) == 0; }
    inline bool top_bit() const { return (hi >> 63) != 0; }
    inline uint8_t bit(int i) const {
        return i < 64 ? ((lo >> i) & 1ULL) : ((hi >> (i - 64)) & 1ULL);
    }

    inline GF128 operator^(const GF128& o) const { return GF128(lo ^ o.lo, hi ^ o.hi); }
    inline GF128& operator^=(const GF128& o) { lo ^= o.lo; hi ^= o.hi; return *this; }
    inline GF128 operator+(const GF128& o) const { return *this ^ o; }
    inline GF128& operator+=(const GF128& o) { return *this ^= o; }
    inline bool operator==(const GF128& o) const { return lo == o.lo && hi == o.hi; }
    inline bool operator!=(const GF128& o) const { return !(*this == o); }
    inline bool operator<(const GF128& o) const { return hi != o.hi ? hi < o.hi : lo < o.lo; }

    // Hardware PCLMULQDQ multiplication mod X^128 + X^7 + X^2 + X + 1 (0x87)
    static inline GF128 mul(const GF128& x, const GF128& y) {
        __m128i a = _mm_set_epi64x((long long)x.hi, (long long)x.lo);
        __m128i b = _mm_set_epi64x((long long)y.hi, (long long)y.lo);

        __m128i t0 = _mm_clmulepi64_si128(a, b, 0x00); // a.lo * b.lo
        __m128i t1 = _mm_clmulepi64_si128(a, b, 0x01); // a.hi * b.lo
        __m128i t2 = _mm_clmulepi64_si128(a, b, 0x10); // a.lo * b.hi
        __m128i t3 = _mm_clmulepi64_si128(a, b, 0x11); // a.hi * b.hi

        __m128i mid = _mm_xor_si128(t1, t2);
        __m128i lo128 = _mm_xor_si128(t0, _mm_slli_si128(mid, 8));
        __m128i hi128 = _mm_xor_si128(t3, _mm_srli_si128(mid, 8));

        // Reduce hi128 * X^128 mod (X^128 + X^7 + X^2 + X + 1)
        // poly = 0x87 = 1 + X + X^2 + X^7
        const __m128i poly = _mm_set_epi64x(0, 0x87);
        __m128i r0 = _mm_clmulepi64_si128(hi128, poly, 0x00); // hi.lo * 0x87
        __m128i r1 = _mm_clmulepi64_si128(hi128, poly, 0x01); // hi.hi * 0x87
        // r1 goes into bits [64..134]
        lo128 = _mm_xor_si128(lo128, r0);
        lo128 = _mm_xor_si128(lo128, _mm_slli_si128(r1, 8));
        // Overflow from r1 into bits [128..134] is in high 64 bits of r1 (only 7 bits)
        __m128i ov = _mm_srli_si128(r1, 8);
        __m128i r2 = _mm_clmulepi64_si128(ov, poly, 0x00);
        __m128i res = _mm_xor_si128(lo128, r2);

        GF128 out;
        _mm_storeu_si128(reinterpret_cast<__m128i*>(&out), res);
        return out;
    }

    inline GF128 operator*(const GF128& o) const { return mul(*this, o); }
    inline GF128& operator*=(const GF128& o) { *this = mul(*this, o); return *this; }

    static inline GF128 sqr(const GF128& x) {
        __m128i a = _mm_set_epi64x((long long)x.hi, (long long)x.lo);
        __m128i lo128 = _mm_clmulepi64_si128(a, a, 0x00);
        __m128i hi128 = _mm_clmulepi64_si128(a, a, 0x11);
        const __m128i poly = _mm_set_epi64x(0, 0x87);
        __m128i r0 = _mm_clmulepi64_si128(hi128, poly, 0x00);
        __m128i r1 = _mm_clmulepi64_si128(hi128, poly, 0x01);
        lo128 = _mm_xor_si128(lo128, r0);
        lo128 = _mm_xor_si128(lo128, _mm_slli_si128(r1, 8));
        __m128i ov = _mm_srli_si128(r1, 8);
        __m128i r2 = _mm_clmulepi64_si128(ov, poly, 0x00);
        __m128i res = _mm_xor_si128(lo128, r2);
        GF128 out;
        _mm_storeu_si128(reinterpret_cast<__m128i*>(&out), res);
        return out;
    }

    static inline GF128 pow_u64(GF128 base, uint64_t exp) {
        GF128 r = one();
        while (exp) {
            if (exp & 1ULL) r = mul(r, base);
            base = sqr(base);
            exp >>= 1;
        }
        return r;
    }

    // Inversion via Itoh-Tsujii addition chain for 2^128 - 2 = 2 * (2^127 - 1)
    // Only 11 multiplications + 127 squarings!
    static inline GF128 inv(const GF128& a) {
        if (a.is_zero()) throw std::runtime_error("GF128::inv of zero");
        auto sqr_k = [](GF128 x, int k) {
            for (int i = 0; i < k; ++i) x = sqr(x);
            return x;
        };
        GF128 x2  = mul(sqr(a), a);               // 2^2 - 1
        GF128 x4  = mul(sqr_k(x2, 2), x2);        // 2^4 - 1
        GF128 x8  = mul(sqr_k(x4, 4), x4);        // 2^8 - 1
        GF128 x16 = mul(sqr_k(x8, 8), x8);        // 2^16 - 1
        GF128 x32 = mul(sqr_k(x16, 16), x16);     // 2^32 - 1
        GF128 x64 = mul(sqr_k(x32, 32), x32);     // 2^64 - 1
        // 2^127 - 1 = (2^64 - 1)*2^63 + (2^63 - 1)
        GF128 x63 = mul(sqr_k(x32, 31), mul(sqr_k(x16, 15), mul(sqr_k(x8, 7),
                    mul(sqr_k(x4, 3), mul(sqr_k(x2, 1), a)))));
        GF128 x127 = mul(sqr_k(x64, 63), x63);
        return sqr(x127); // 2^128 - 2
    }

    // Montgomery batch inversion (1 inv + 3(n-1) muls)
    static inline std::vector<GF128> batch_inv(const std::vector<GF128>& xs) {
        size_t n = xs.size();
        std::vector<GF128> out(n);
        if (n == 0) return out;
        GF128 acc = one();
        for (size_t i = 0; i < n; ++i) {
            out[i] = acc;
            acc = mul(acc, xs[i]);
        }
        acc = inv(acc);
        for (size_t i = n; i-- > 0;) {
            out[i] = mul(acc, out[i]);
            acc = mul(acc, xs[i]);
        }
        return out;
    }
};

// Polynomial arithmetic over GF(2^128) (ascending degree order)
using Poly = std::vector<GF128>;

inline void poly_trim(Poly& p) {
    while (!p.empty() && p.back().is_zero()) p.pop_back();
}

inline GF128 poly_eval(const Poly& p, GF128 x) {
    GF128 r = GF128::zero();
    for (size_t i = p.size(); i-- > 0;) {
        r = GF128::mul(r, x) ^ p[i];
    }
    return r;
}

inline Poly poly_mul_schoolbook(const Poly& a, const Poly& b) {
    if (a.empty() || b.empty()) return {};
    Poly r(a.size() + b.size() - 1, GF128::zero());
    for (size_t i = 0; i < a.size(); ++i) {
        if (a[i].is_zero()) continue;
        GF128 ai = a[i];
        for (size_t j = 0; j < b.size(); ++j) {
            r[i + j] ^= GF128::mul(ai, b[j]);
        }
    }
    poly_trim(r);
    return r;
}

// ============================================================================
// Cantor / Gao-Mateer Additive FFT over GF(2^128) (characteristic 2)
// Exact O(N log^2 N) XOR basis conversion + O(N log N) GF128 butterfly muls!
// ============================================================================
struct CantorFFT {
    static constexpr int MAX_K = 18; // supports up to N = 2^18 = 262,144
    std::array<GF128, MAX_K + 1> v;
    std::vector<GF128> shift; // shift[b] = XOR_{t: bit t of b is 1} v[t+1]

    static const CantorFFT& instance() {
        static CantorFFT inst;
        return inst;
    }

    // Pure-XOR Taylor expansion in powers of (x^2 + x) on length n = 2^k
    static inline void taylor_fwd(GF128* a, size_t n) {
        for (size_t step = n >> 2; step >= 1; step >>= 1) {
            size_t blk = step << 2;
            for (size_t base = 0; base < n; base += blk) {
                GF128* p1 = a + base + step;
                GF128* p2 = a + base + 2 * step;
                GF128* p3 = a + base + 3 * step;
                for (size_t j = 0; j < step; ++j) p2[j] ^= p3[j];
                for (size_t j = 0; j < step; ++j) p1[j] ^= p2[j];
            }
        }
    }

    static inline void taylor_inv(GF128* a, size_t n) {
        for (size_t step = 1; step <= (n >> 2); step <<= 1) {
            size_t blk = step << 2;
            for (size_t base = 0; base < n; base += blk) {
                GF128* p1 = a + base + step;
                GF128* p2 = a + base + 2 * step;
                GF128* p3 = a + base + 3 * step;
                for (size_t j = 0; j < step; ++j) p1[j] ^= p2[j];
                for (size_t j = 0; j < step; ++j) p2[j] ^= p3[j];
            }
        }
    }

    // Monomial basis -> Cantor novel polynomial basis (pure XORs, zero GF128 muls!)
    static void mono_to_novel(GF128* a, size_t n, GF128* tmp) {
        if (n <= 2) return;
        taylor_fwd(a, n);
        size_t h = n >> 1;
        for (size_t j = 0; j < h; ++j) {
            tmp[j] = a[2 * j];
            tmp[h + j] = a[2 * j + 1];
        }
        std::memcpy(a, tmp, n * sizeof(GF128));
        mono_to_novel(a, h, tmp);
        mono_to_novel(a + h, h, tmp + h);
        for (size_t j = 0; j < h; ++j) {
            tmp[2 * j] = a[j];
            tmp[2 * j + 1] = a[h + j];
        }
        std::memcpy(a, tmp, n * sizeof(GF128));
    }

    // Cantor novel polynomial basis -> Monomial basis (exact inverse of mono_to_novel)
    static void novel_to_mono(GF128* a, size_t n, GF128* tmp) {
        if (n <= 2) return;
        size_t h = n >> 1;
        for (size_t j = 0; j < h; ++j) {
            tmp[j] = a[2 * j];
            tmp[h + j] = a[2 * j + 1];
        }
        std::memcpy(a, tmp, n * sizeof(GF128));
        novel_to_mono(a, h, tmp);
        novel_to_mono(a + h, h, tmp + h);
        for (size_t j = 0; j < h; ++j) {
            tmp[2 * j] = a[j];
            tmp[2 * j + 1] = a[h + j];
        }
        std::memcpy(a, tmp, n * sizeof(GF128));
        taylor_inv(a, n);
    }

    // Forward additive FFT: novel basis -> evaluations on V_k = span(v_0..v_{k-1})
    inline void fft_fwd(GF128* c, int k) const {
        size_t n = 1ULL << k;
        for (int i = k - 1; i >= 0; --i) {
            size_t half = 1ULL << i;
            size_t blk = half << 1;
            size_t nblk = n >> (i + 1);
            for (size_t b = 0; b < nblk; ++b) {
                GF128 s = shift[b];
                GF128* lo = c + b * blk;
                GF128* hi = lo + half;
                if (s.is_zero()) {
                    for (size_t j = 0; j < half; ++j) hi[j] ^= lo[j];
                } else {
                    for (size_t j = 0; j < half; ++j) {
                        GF128 t = hi[j];
                        lo[j] ^= GF128::mul(s, t);
                        hi[j] = lo[j] ^ t;
                    }
                }
            }
        }
    }

    // Inverse additive FFT: evaluations on V_k -> novel basis
    inline void fft_inv(GF128* c, int k) const {
        size_t n = 1ULL << k;
        for (int i = 0; i < k; ++i) {
            size_t half = 1ULL << i;
            size_t blk = half << 1;
            size_t nblk = n >> (i + 1);
            for (size_t b = 0; b < nblk; ++b) {
                GF128 s = shift[b];
                GF128* lo = c + b * blk;
                GF128* hi = lo + half;
                if (s.is_zero()) {
                    for (size_t j = 0; j < half; ++j) hi[j] ^= lo[j];
                } else {
                    for (size_t j = 0; j < half; ++j) {
                        GF128 t = lo[j] ^ hi[j];
                        lo[j] ^= GF128::mul(s, t);
                        hi[j] = t;
                    }
                }
            }
        }
    }

    // Transform monomial polynomial into evaluations on V_k (size 2^k)
    inline void eval_on_subspace(const Poly& a, int k, std::vector<GF128>& out, std::vector<GF128>& tmp) const {
        size_t n = 1ULL << k;
        out.assign(n, GF128::zero());
        if (!a.empty()) std::memcpy(out.data(), a.data(), std::min(n, a.size()) * sizeof(GF128));
        tmp.resize(n);
        mono_to_novel(out.data(), n, tmp.data());
        fft_fwd(out.data(), k);
    }

    // Interpolate evaluations on V_k back into monomial polynomial of length <= out_len
    inline Poly interp_from_subspace(std::vector<GF128>& ev, int k, size_t out_len, std::vector<GF128>& tmp) const {
        size_t n = 1ULL << k;
        tmp.resize(n);
        fft_inv(ev.data(), k);
        novel_to_mono(ev.data(), n, tmp.data());
        Poly r(ev.begin(), ev.begin() + std::min(n, out_len));
        poly_trim(r);
        return r;
    }

    inline Poly mul_fft(const Poly& a, const Poly& b) const {
        if (a.empty() || b.empty()) return {};
        size_t rlen = a.size() + b.size() - 1;
        int k = 1;
        while ((1ULL << k) < rlen) ++k;
        std::vector<GF128> fa, fb, tmp;
        if (k >= 13) {
            #pragma omp task shared(a, fa)
            { std::vector<GF128> t; eval_on_subspace(a, k, fa, t); }
            #pragma omp task shared(b, fb)
            { std::vector<GF128> t; eval_on_subspace(b, k, fb, t); }
            #pragma omp taskwait
        } else {
            eval_on_subspace(a, k, fa, tmp);
            eval_on_subspace(b, k, fb, tmp);
        }
        size_t n = 1ULL << k;
        for (size_t i = 0; i < n; ++i) fa[i] = GF128::mul(fa[i], fb[i]);
        return interp_from_subspace(fa, k, rlen, tmp);
    }

private:
    CantorFFT() {
        // Build F_2 linear solver for L(y) = y^2 + y over GF(2^128) (kernel = {0, 1})
        // Basis inputs e_1 .. e_127 (skip e_0 = 1 which is in ker L)
        struct Row { GF128 img; GF128 pre; };
        std::array<Row, 128> basis{};
        std::array<bool, 128> has{};
        has.fill(false);
        for (int bit = 1; bit < 128; ++bit) {
            GF128 x = (bit < 64) ? GF128(1ULL << bit, 0) : GF128(0, 1ULL << (bit - 64));
            GF128 y = GF128::sqr(x) ^ x;
            GF128 pre = x;
            for (int p = 127; p >= 0; --p) {
                if (!y.bit(p)) continue;
                if (has[p]) {
                    y ^= basis[p].img;
                    pre ^= basis[p].pre;
                } else {
                    basis[p] = {y, pre};
                    has[p] = true;
                    break;
                }
            }
        }
        auto solve_as = [&](GF128 target) -> GF128 {
            GF128 y = target, sol = GF128::zero();
            for (int p = 127; p >= 0; --p) {
                if (y.bit(p)) {
                    assert(has[p]);
                    y ^= basis[p].img;
                    sol ^= basis[p].pre;
                }
            }
            assert(y.is_zero());
            assert((GF128::sqr(sol) ^ sol) == target);
            return sol;
        };

        v[0] = GF128::one();
        for (int i = 1; i <= MAX_K; ++i) {
            v[i] = solve_as(v[i - 1]);
        }
        size_t nshift = 1ULL << (MAX_K - 1);
        shift.assign(nshift, GF128::zero());
        for (size_t b = 1; b < nshift; ++b) {
            int lsb = __builtin_ctzll(b);
            shift[b] = shift[b ^ (1ULL << lsb)] ^ v[lsb + 1];
        }
    }
};

inline Poly poly_mul_karatsuba(const Poly& a, const Poly& b) {
    if (a.empty() || b.empty()) return {};
    if (a.size() < 48 || b.size() < 48) return poly_mul_schoolbook(a, b);
    size_t n = std::max(a.size(), b.size());
    size_t m = n / 2;

    Poly a0(a.begin(), a.begin() + std::min(m, a.size()));
    Poly a1 = a.size() > m ? Poly(a.begin() + m, a.end()) : Poly{};
    Poly b0(b.begin(), b.begin() + std::min(m, b.size()));
    Poly b1 = b.size() > m ? Poly(b.begin() + m, b.end()) : Poly{};

    Poly sa(std::max(a0.size(), a1.size()), GF128::zero());
    for (size_t i = 0; i < a0.size(); ++i) sa[i] ^= a0[i];
    for (size_t i = 0; i < a1.size(); ++i) sa[i] ^= a1[i];
    Poly sb(std::max(b0.size(), b1.size()), GF128::zero());
    for (size_t i = 0; i < b0.size(); ++i) sb[i] ^= b0[i];
    for (size_t i = 0; i < b1.size(); ++i) sb[i] ^= b1[i];

    Poly z0 = poly_mul_karatsuba(a0, b0);
    Poly z2 = poly_mul_karatsuba(a1, b1);
    Poly z1 = poly_mul_karatsuba(sa, sb);
    if (z1.size() < std::max(z0.size(), z2.size())) z1.resize(std::max(z0.size(), z2.size()), GF128::zero());
    for (size_t i = 0; i < z0.size(); ++i) z1[i] ^= z0[i];
    for (size_t i = 0; i < z2.size(); ++i) z1[i] ^= z2[i];

    Poly r(a.size() + b.size() - 1, GF128::zero());
    for (size_t i = 0; i < z0.size(); ++i) r[i] ^= z0[i];
    for (size_t i = 0; i < z1.size() && i + m < r.size(); ++i) r[i + m] ^= z1[i];
    for (size_t i = 0; i < z2.size() && i + 2 * m < r.size(); ++i) r[i + 2 * m] ^= z2[i];
    poly_trim(r);
    return r;
}

inline Poly poly_mul(const Poly& a, const Poly& b) {
    if (a.empty() || b.empty()) return {};
    if (a.size() < 48 || b.size() < 48) return poly_mul_schoolbook(a, b);
    size_t rlen = a.size() + b.size() - 1;
    if (rlen >= 256 && rlen <= (1ULL << CantorFFT::MAX_K)) {
        return CantorFFT::instance().mul_fft(a, b);
    }
    return poly_mul_karatsuba(a, b);
}

// Formal derivative in characteristic 2: d/dT (sum c_i T^i) = sum_{odd i} c_i T^{i-1}
inline Poly poly_deriv(const Poly& p) {
    if (p.size() <= 1) return {};
    Poly d(p.size() - 1, GF128::zero());
    for (size_t i = 1; i < p.size(); i += 2) {
        d[i - 1] = p[i];
    }
    poly_trim(d);
    return d;
}

// Polynomial division remainder: a mod b (Newton / schoolbook)
inline Poly poly_mod_schoolbook(Poly a, const Poly& b) {
    poly_trim(a);
    size_t db = b.size() - 1;
    if (a.size() < b.size()) return a;
    GF128 inv_lead = (b[db] == GF128::one()) ? GF128::one() : GF128::inv(b[db]);
    for (size_t i = a.size() - 1; i >= db; --i) {
        if (!a[i].is_zero()) {
            GF128 coef = (inv_lead == GF128::one()) ? a[i] : GF128::mul(a[i], inv_lead);
            size_t shift = i - db;
            for (size_t j = 0; j <= db; ++j) {
                a[shift + j] ^= GF128::mul(coef, b[j]);
            }
        }
        if (i == db) break;
    }
    a.resize(db);
    poly_trim(a);
    return a;
}

inline Poly poly_rev(const Poly& p, size_t len) {
    Poly r(len, GF128::zero());
    for (size_t i = 0; i < std::min(len, p.size()); ++i) {
        r[len - 1 - i] = p[i];
    }
    return r;
}

// Inverse of p mod X^m via Newton iteration in char 2:
// g' = p * g^2 mod X^{2k}, using even/odd split p(X) = p_e(X^2) + X*p_o(X^2)
// so each Newton step does two half-size multiplications (33% fewer ops + parallel).
inline Poly poly_inv_mod_xk(const Poly& p, size_t m) {
    if (m == 0) return {};
    Poly g = {GF128::inv(p[0])};
    size_t k = 1;
    while (k < m) {
        size_t nk = std::min(2 * k, m);
        size_t p_lim = std::min(nk, p.size());
        size_t ne = (p_lim + 1) / 2;
        size_t no = p_lim / 2;
        Poly pe(ne, GF128::zero()), po(no, GF128::zero());
        for (size_t i = 0; i < ne; ++i) pe[i] = p[2 * i];
        for (size_t i = 0; i < no; ++i) po[i] = p[2 * i + 1];
        size_t gs_len = std::min(g.size(), (nk + 1) / 2);
        Poly g_sq(gs_len);
        for (size_t i = 0; i < gs_len; ++i) g_sq[i] = GF128::sqr(g[i]);

        Poly ev, od;
        if (nk >= 4096) {
            #pragma omp task shared(ev, pe, g_sq)
            ev = poly_mul(pe, g_sq);
            #pragma omp task shared(od, po, g_sq)
            od = poly_mul(po, g_sq);
            #pragma omp taskwait
        } else {
            ev = poly_mul(pe, g_sq);
            od = poly_mul(po, g_sq);
        }
        g.assign(nk, GF128::zero());
        for (size_t i = 0; i < ev.size() && 2 * i < nk; ++i) g[2 * i] = ev[i];
        for (size_t i = 0; i < od.size() && 2 * i + 1 < nk; ++i) g[2 * i + 1] = od[i];
        k = nk;
    }
    return g;
}

inline Poly poly_mod_fast(const Poly& a, const Poly& b) {
    size_t db = b.size() - 1;
    if (a.size() <= db) return a;
    if (db < 64 || a.size() - db < 64) return poly_mod_schoolbook(a, b);
    size_t da = a.size() - 1;
    size_t dq = da - db + 1;
    // Only top dq coefficients of rev(b) and rev(a) affect rev(q) mod X^{dq}
    Poly rev_b(dq, GF128::zero());
    for (size_t i = 0; i < dq && i <= db; ++i) rev_b[i] = b[db - i];
    Poly inv_rb = poly_inv_mod_xk(rev_b, dq);
    Poly rev_a(dq, GF128::zero());
    for (size_t i = 0; i < dq; ++i) rev_a[i] = a[da - i];
    Poly rev_q = poly_mul(rev_a, inv_rb);
    rev_q.resize(dq);
    Poly q = poly_rev(rev_q, dq);
    Poly qb = poly_mul(q, b);
    Poly r(db, GF128::zero());
    for (size_t i = 0; i < db; ++i) {
        GF128 ai = i < a.size() ? a[i] : GF128::zero();
        GF128 qbi = i < qb.size() ? qb[i] : GF128::zero();
        r[i] = ai ^ qbi;
    }
    poly_trim(r);
    return r;
}

// Fast O(n log^2 n) Subproduct Tree for Lagrange weights w_i = 1 / A'(x_i)
// Lean memory footprint (no redundant inv_rev cache) + fully parallel top-down mod_node.
struct SubproductTree {
    size_t n;
    std::vector<Poly> tree;

    void build(const std::vector<GF128>& pts) {
        (void)CantorFFT::instance(); // ensure thread-safe lazy init before OpenMP tasks
        n = pts.size();
        tree.resize(4 * n);
        build_rec(1, 0, n, pts);
    }

    void build_rec(size_t node, size_t l, size_t r, const std::vector<GF128>& pts) {
        if (r - l == 1) {
            tree[node] = {pts[l], GF128::one()};
            return;
        }
        if (r - l <= 32) {
            Poly p = {GF128::one()};
            for (size_t i = l; i < r; ++i) {
                Poly next(p.size() + 1, GF128::zero());
                for (size_t j = 0; j < p.size(); ++j) {
                    next[j] ^= GF128::mul(p[j], pts[i]);
                    next[j + 1] ^= p[j];
                }
                p = std::move(next);
            }
            tree[node] = std::move(p);
            return;
        }
        size_t mid = (l + r) / 2;
        if (r - l >= 2048) {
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

    // Bostan-Lecerf-Schost (2003) Transposed Multipoint Evaluation:
    // ZERO Newton inversions below the root; shares FFT(S1) & FFT(S2) across left & right children!
    static inline void bls_split_pair(
        const Poly& S1, const Poly& S2,
        const Poly& M_L, size_t nL,
        const Poly& M_R, size_t nR,
        Poly& SL1, Poly& SL2, Poly& SR1, Poly& SR2)
    {
        size_t m = nL + nR;
        SL1.assign(nL, GF128::zero());
        SL2.assign(nL, GF128::zero());
        SR1.assign(nR, GF128::zero());
        SR2.assign(nR, GF128::zero());
        if (m < 128) {
            for (size_t j = 0; j < nL; ++j) {
                GF128 a1 = GF128::zero(), a2 = GF128::zero();
                for (size_t a = 0; a <= nR; ++a) {
                    GF128 c = M_R[nR - a]; // rev(M_R)[a]
                    if (c.is_zero()) continue;
                    size_t idx = nR + j - a;
                    a1 ^= GF128::mul(c, S1[idx]);
                    a2 ^= GF128::mul(c, S2[idx]);
                }
                SL1[j] = a1; SL2[j] = a2;
            }
            for (size_t j = 0; j < nR; ++j) {
                GF128 a1 = GF128::zero(), a2 = GF128::zero();
                for (size_t a = 0; a <= nL; ++a) {
                    GF128 c = M_L[nL - a]; // rev(M_L)[a]
                    if (c.is_zero()) continue;
                    size_t idx = nL + j - a;
                    a1 ^= GF128::mul(c, S1[idx]);
                    a2 ^= GF128::mul(c, S2[idx]);
                }
                SR1[j] = a1; SR2[j] = a2;
            }
            return;
        }
        const auto& fft = CantorFFT::instance();
        size_t need = m + std::max(nL, nR) + 1;
        int k = 1;
        while ((1ULL << k) < need) ++k;
        size_t N = 1ULL << k;

        Poly rev_MR = poly_rev(M_R, nR + 1);
        Poly rev_ML = poly_rev(M_L, nL + 1);
        std::vector<GF128> fS1, fS2, fMR, fML;
        if (m >= 8192) {
            #pragma omp task shared(fft, S1, fS1)
            { std::vector<GF128> t; fft.eval_on_subspace(S1, k, fS1, t); }
            #pragma omp task shared(fft, S2, fS2)
            { std::vector<GF128> t; fft.eval_on_subspace(S2, k, fS2, t); }
            #pragma omp task shared(fft, rev_MR, fMR)
            { std::vector<GF128> t; fft.eval_on_subspace(rev_MR, k, fMR, t); }
            #pragma omp task shared(fft, rev_ML, fML)
            { std::vector<GF128> t; fft.eval_on_subspace(rev_ML, k, fML, t); }
            #pragma omp taskwait
        } else {
            std::vector<GF128> tmp;
            fft.eval_on_subspace(S1, k, fS1, tmp);
            fft.eval_on_subspace(S2, k, fS2, tmp);
            fft.eval_on_subspace(rev_MR, k, fMR, tmp);
            fft.eval_on_subspace(rev_ML, k, fML, tmp);
        }

        std::vector<GF128> pL1(N), pL2(N), pR1(N), pR2(N);
        for (size_t i = 0; i < N; ++i) {
            GF128 s1 = fS1[i], s2 = fS2[i], mr = fMR[i], ml = fML[i];
            pL1[i] = GF128::mul(s1, mr);
            pL2[i] = GF128::mul(s2, mr);
            pR1[i] = GF128::mul(s1, ml);
            pR2[i] = GF128::mul(s2, ml);
        }
        if (m >= 8192) {
            #pragma omp task shared(fft, pL1)
            { std::vector<GF128> t(N); fft.fft_inv(pL1.data(), k); CantorFFT::novel_to_mono(pL1.data(), N, t.data()); }
            #pragma omp task shared(fft, pL2)
            { std::vector<GF128> t(N); fft.fft_inv(pL2.data(), k); CantorFFT::novel_to_mono(pL2.data(), N, t.data()); }
            #pragma omp task shared(fft, pR1)
            { std::vector<GF128> t(N); fft.fft_inv(pR1.data(), k); CantorFFT::novel_to_mono(pR1.data(), N, t.data()); }
            #pragma omp task shared(fft, pR2)
            { std::vector<GF128> t(N); fft.fft_inv(pR2.data(), k); CantorFFT::novel_to_mono(pR2.data(), N, t.data()); }
            #pragma omp taskwait
        } else {
            std::vector<GF128> tmp(N);
            fft.fft_inv(pL1.data(), k); CantorFFT::novel_to_mono(pL1.data(), N, tmp.data());
            fft.fft_inv(pL2.data(), k); CantorFFT::novel_to_mono(pL2.data(), N, tmp.data());
            fft.fft_inv(pR1.data(), k); CantorFFT::novel_to_mono(pR1.data(), N, tmp.data());
            fft.fft_inv(pR2.data(), k); CantorFFT::novel_to_mono(pR2.data(), N, tmp.data());
        }

        for (size_t j = 0; j < nL; ++j) { SL1[j] = pL1[nR + j]; SL2[j] = pL2[nR + j]; }
        for (size_t j = 0; j < nR; ++j) { SR1[j] = pR1[nL + j]; SR2[j] = pR2[nL + j]; }
    }

    static inline void bls_leaf_pair(
        const Poly& S1, const Poly& S2, const Poly& M,
        size_t l, size_t r, const std::vector<GF128>& pts,
        std::vector<GF128>& out1, std::vector<GF128>& out2)
    {
        size_t m = r - l;
        Poly rem1(m, GF128::zero()), rem2(m, GF128::zero());
        for (size_t j = 0; j < m; ++j) {
            GF128 v1 = GF128::zero(), v2 = GF128::zero();
            for (size_t a = 0; a <= j; ++a) {
                GF128 c = M[m - (j - a)];
                v1 ^= GF128::mul(S1[a], c);
                v2 ^= GF128::mul(S2[a], c);
            }
            rem1[m - 1 - j] = v1;
            rem2[m - 1 - j] = v2;
        }
        for (size_t i = l; i < r; ++i) {
            out1[i] = poly_eval(rem1, pts[i]);
            out2[i] = poly_eval(rem2, pts[i]);
        }
    }

    void eval_pair_bls_rec(size_t node, size_t l, size_t r, const Poly& S1, const Poly& S2,
                           const std::vector<GF128>& pts,
                           std::vector<GF128>& out1, std::vector<GF128>& out2) const {
        if (r - l <= 32) {
            bls_leaf_pair(S1, S2, tree[node], l, r, pts, out1, out2);
            return;
        }
        size_t mid = (l + r) / 2;
        size_t nL = mid - l, nR = r - mid;
        Poly SL1, SL2, SR1, SR2;
        bls_split_pair(S1, S2, tree[2 * node], nL, tree[2 * node + 1], nR, SL1, SL2, SR1, SR2);
        if (r - l >= 2048) {
            #pragma omp task shared(pts, out1, out2) firstprivate(SL1, SL2)
            eval_pair_bls_rec(2 * node, l, mid, SL1, SL2, pts, out1, out2);
            #pragma omp task shared(pts, out1, out2) firstprivate(SR1, SR2)
            eval_pair_bls_rec(2 * node + 1, mid, r, SR1, SR2, pts, out1, out2);
            #pragma omp taskwait
        } else {
            eval_pair_bls_rec(2 * node, l, mid, SL1, SL2, pts, out1, out2);
            eval_pair_bls_rec(2 * node + 1, mid, r, SR1, SR2, pts, out1, out2);
        }
    }

    // Split multipoint_eval_pair into (1) input-only preparation (can overlap Stage 4 RTT!)
    // and (2) L_poly-dependent evaluation once L_poly arrives.
    void prepare_for_eval(Poly& out_deriv, Poly& out_inv_root) const {
        out_deriv = poly_deriv(tree[1]);
        if (n > 32) {
            Poly rev_M = poly_rev(tree[1], n + 1);
            out_inv_root = poly_inv_mod_xk(rev_M, n);
        }
    }

    void multipoint_eval_pair_with_inv(
        const Poly& f1, const Poly& f2, const Poly& inv_root,
        const std::vector<GF128>& pts,
        std::vector<GF128>& out1, std::vector<GF128>& out2) const
    {
        out1.resize(n);
        out2.resize(n);
        if (n <= 32) {
            for (size_t i = 0; i < n; ++i) {
                out1[i] = poly_eval(f1, pts[i]);
                out2[i] = poly_eval(f2, pts[i]);
            }
            return;
        }
        Poly r1 = (f1.size() <= n) ? f1 : poly_mod_fast(f1, tree[1]);
        Poly r2 = (f2.size() <= n) ? f2 : poly_mod_fast(f2, tree[1]);
        Poly rev_f1 = poly_rev(r1, n);
        Poly rev_f2 = poly_rev(r2, n);
        Poly S1, S2;
        if (n >= 4096) {
            const auto& fft = CantorFFT::instance();
            int k = 1;
            while ((1ULL << k) < 2 * n) ++k;
            size_t N = 1ULL << k;
            std::vector<GF128> fI, f1e, f2e;
            #pragma omp task shared(fft, inv_root, fI)
            { std::vector<GF128> t; fft.eval_on_subspace(inv_root, k, fI, t); }
            #pragma omp task shared(fft, rev_f1, f1e)
            { std::vector<GF128> t; fft.eval_on_subspace(rev_f1, k, f1e, t); }
            #pragma omp task shared(fft, rev_f2, f2e)
            { std::vector<GF128> t; fft.eval_on_subspace(rev_f2, k, f2e, t); }
            #pragma omp taskwait
            for (size_t i = 0; i < N; ++i) {
                f1e[i] = GF128::mul(f1e[i], fI[i]);
                f2e[i] = GF128::mul(f2e[i], fI[i]);
            }
            #pragma omp task shared(fft, f1e, S1)
            { std::vector<GF128> t; S1 = fft.interp_from_subspace(f1e, k, n, t); S1.resize(n, GF128::zero()); }
            #pragma omp task shared(fft, f2e, S2)
            { std::vector<GF128> t; S2 = fft.interp_from_subspace(f2e, k, n, t); S2.resize(n, GF128::zero()); }
            #pragma omp taskwait
        } else {
            S1 = poly_mul(rev_f1, inv_root); S1.resize(n, GF128::zero());
            S2 = poly_mul(rev_f2, inv_root); S2.resize(n, GF128::zero());
        }
        eval_pair_bls_rec(1, 0, n, S1, S2, pts, out1, out2);
    }

    void multipoint_eval_pair(const Poly& f1, const Poly& f2, const std::vector<GF128>& pts,
                              std::vector<GF128>& out1, std::vector<GF128>& out2) const {
        Poly dummy_d, inv_root;
        if (n > 32) {
            Poly rev_M = poly_rev(tree[1], n + 1);
            inv_root = poly_inv_mod_xk(rev_M, n);
        }
        multipoint_eval_pair_with_inv(f1, f2, inv_root, pts, out1, out2);
    }

    std::vector<GF128> multipoint_eval(const Poly& f, const std::vector<GF128>& pts) const {
        std::vector<GF128> out1, out2;
        Poly zero_p = {GF128::zero()};
        multipoint_eval_pair(f, zero_p, pts, out1, out2);
        return out1;
    }
};

// Compute w_i = 1 / A'_real(x_i) for n distinct real points in O(n log^2 n)
inline std::vector<GF128> compute_lagrange_weights(const std::vector<GF128>& pts) {
    (void)CantorFFT::instance();
    SubproductTree st;
    #pragma omp parallel
    {
        #pragma omp single
        st.build(pts);
    }
    Poly deriv = poly_deriv(st.tree[1]);
    std::vector<GF128> evals;
    #pragma omp parallel
    {
        #pragma omp single
        evals = st.multipoint_eval(deriv, pts);
    }
    return GF128::batch_inv(evals);
}

// Build ONE SubproductTree and evaluate BOTH L(pts) and Lagrange weights 1/A'(pts) simultaneously
// in a single fused traversal that shares each ephemeral Newton inverse across (L, A')!
inline void eval_poly_and_lagrange_weights(
    const Poly& L_poly, const std::vector<GF128>& pts,
    std::vector<GF128>& out_L, std::vector<GF128>& out_w)
{
    (void)CantorFFT::instance();
    SubproductTree st;
    #pragma omp parallel
    {
        #pragma omp single
        st.build(pts);
    }
    Poly deriv = poly_deriv(st.tree[1]);
    std::vector<GF128> d_evals;
    #pragma omp parallel
    {
        #pragma omp single
        st.multipoint_eval_pair(L_poly, deriv, pts, out_L, d_evals);
    }
    out_w = GF128::batch_inv(d_evals);
}

// Evaluate polynomial L(T) of degree < n at m points in O((n+m) log^2 n)
inline std::vector<GF128> multipoint_eval_poly(const Poly& f, const std::vector<GF128>& pts) {
    SubproductTree st;
    #pragma omp parallel
    {
        #pragma omp single
        st.build(pts);
    }
    std::vector<GF128> evals;
    #pragma omp parallel
    {
        #pragma omp single
        evals = st.multipoint_eval(f, pts);
    }
    return evals;
}

// Subfield GF(256) embedded in GF(2^128) matching ports03.cjs & packed03.cjs exactly!
struct ByteCode {
    GF128 theta;
    std::array<GF128, 256> E;
    std::array<uint8_t, 256> log_tbl;
    std::array<uint8_t, 256> exp_tbl;
    std::array<std::array<uint8_t, 256>, 256> mul_tbl;
    std::array<std::array<uint8_t, 16>, 31> ext_weights;
    std::array<std::array<GF128, 256>, 16> from_tbl;
    std::array<std::array<GF128, 256>, 31> join_tbl;
    std::array<std::vector<int>, 120> parity;

    static const ByteCode& instance() {
        static ByteCode inst;
        return inst;
    }

    inline uint8_t times(uint8_t x, uint8_t y) const { return mul_tbl[x][y]; }

    inline std::array<uint8_t, 31> extend(const uint8_t* x16) const {
        std::array<uint8_t, 31> out{};
        for (int j = 0; j < 31; ++j) {
            uint8_t acc = 0;
            for (int i = 0; i < 16; ++i) {
                acc ^= mul_tbl[ext_weights[j][i]][x16[i]];
            }
            out[j] = acc;
        }
        return out;
    }

    inline GF128 from16(const uint8_t* x16) const {
        GF128 acc = GF128::zero();
        for (int i = 0; i < 16; ++i) acc ^= from_tbl[i][x16[i]];
        return acc;
    }

    inline GF128 join31(const uint8_t* x31) const {
        GF128 acc = GF128::zero();
        for (int i = 0; i < 31; ++i) acc ^= join_tbl[i][x31[i]];
        return acc;
    }

private:
    static GF128 pow_u128_div255(GF128 base) {
        // (2^128 - 1) / 255 = sum_{k=0}^{15} 2^{8k}
        GF128 r = GF128::one();
        GF128 cur = base;
        for (int k = 0; k < 16; ++k) {
            r = GF128::mul(r, cur);
            for (int s = 0; s < 8; ++s) cur = GF128::sqr(cur);
        }
        return r;
    }

    ByteCode() {
        theta = GF128::zero();
        for (uint64_t i = 2; i < 256; ++i) {
            GF128 p = pow_u128_div255(GF128::from_u64(i));
            if (GF128::pow_u64(p, 85) != GF128::one() &&
                GF128::pow_u64(p, 51) != GF128::one() &&
                GF128::pow_u64(p, 15) != GF128::one()) {
                theta = p;
                break;
            }
        }
        assert(!theta.is_zero() && GF128::pow_u64(theta, 255) == GF128::one());
        std::array<GF128, 8> basis;
        for (int i = 0; i < 8; ++i) basis[i] = GF128::pow_u64(theta, i);
        for (int i = 0; i < 256; ++i) {
            GF128 s = GF128::zero();
            for (int j = 0; j < 8; ++j) if ((i >> j) & 1) s ^= basis[j];
            E[i] = s;
        }
        auto find_id = [&](GF128 v) -> uint8_t {
            for (int i = 0; i < 256; ++i) if (E[i] == v) return (uint8_t)i;
            throw std::runtime_error("GF256 element not found");
        };
        log_tbl.fill(0);
        exp_tbl.fill(0);
        GF128 x = GF128::one();
        for (int i = 0; i < 255; ++i) {
            uint8_t id = find_id(x);
            exp_tbl[i] = id;
            log_tbl[id] = (uint8_t)i;
            x = GF128::mul(x, theta);
        }
        for (int a = 0; a < 256; ++a) {
            for (int b = 0; b < 256; ++b) {
                mul_tbl[a][b] = (a && b) ? exp_tbl[(log_tbl[a] + log_tbl[b]) % 255] : 0;
            }
        }
        auto weight = [&](int n, int i, GF128 t) -> GF128 {
            GF128 a = GF128::one();
            uint8_t b = 1;
            for (int j = 0; j < n; ++j) if (i != j) {
                a = GF128::mul(a, t ^ E[j]);
                b = mul_tbl[b][i ^ j];
            }
            return GF128::mul(a, E[exp_tbl[(255 - log_tbl[b]) % 255]]);
        };
        for (int j = 0; j < 31; ++j) {
            for (int i = 0; i < 16; ++i) {
                ext_weights[j][i] = find_id(weight(16, i, E[j]));
            }
        }
        for (int i = 0; i < 16; ++i) {
            GF128 c = weight(16, i, GF128::from_u64(2));
            for (int v = 0; v < 256; ++v) from_tbl[i][v] = GF128::mul(c, E[v]);
        }
        for (int i = 0; i < 31; ++i) {
            GF128 c = weight(31, i, GF128::from_u64(2));
            for (int v = 0; v < 256; ++v) join_tbl[i][v] = GF128::mul(c, E[v]);
        }
        for (int i = 0; i < 120; ++i) parity[i] = {128 + i};
        for (int k = 0; k < 128; ++k) {
            uint8_t in16[16] = {};
            in16[k >> 3] = (uint8_t)(128 >> (k & 7));
            auto out = extend(in16);
            for (int i = 0; i < 120; ++i) {
                if (out[16 + (i >> 3)] & (128 >> (i & 7))) parity[i].push_back(k);
            }
        }
    }
};

// Lagrange interpolation of degree < d polynomial at k from evaluations at 0..d-1
inline GF128 interpolate_at(const std::vector<GF128>& ys, GF128 k) {
    size_t d = ys.size();
    if (k.hi == 0 && k.lo < d) return ys[k.lo];
    std::vector<GF128> num(d), den(d);
    for (size_t i = 0; i < d; ++i) {
        GF128 a = ys[i], b = GF128::one();
        for (size_t j = 0; j < d; ++j) if (i != j) {
            a = GF128::mul(a, k ^ GF128::from_u64(j));
            b = GF128::mul(b, GF128::from_u64(i ^ j));
        }
        num[i] = a;
        den[i] = b;
    }
    auto inv_d = GF128::batch_inv(den);
    GF128 z = GF128::zero();
    for (size_t i = 0; i < d; ++i) z ^= GF128::mul(inv_d[i], num[i]);
    return z;
}

} // namespace scalepsi
