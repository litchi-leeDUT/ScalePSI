#pragma once
#include "gf128.hpp"
#include <openssl/sha.h>
#include <openssl/evp.h>
#include <openssl/rand.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <openssl/bn.h>
#include <immintrin.h>
#include <array>
#include <vector>
#include <string>
#include <cstring>
#include <stdexcept>

namespace scalepsi {

using Digest = std::array<uint8_t, 32>;

inline void random_bytes(uint8_t* dst, size_t n) {
    if (n == 0) return;
    if (RAND_bytes(dst, (int)n) != 1) throw std::runtime_error("RAND_bytes failed");
}

inline GF128 random_gf128() {
    uint8_t b[16];
    random_bytes(b, 16);
    return GF128::from_bytes(b);
}

inline Digest random_digest() {
    Digest d;
    random_bytes(d.data(), 32);
    return d;
}

inline Digest sha256_bytes(const void* data, size_t len) {
    Digest out;
    SHA256(static_cast<const uint8_t*>(data), len, out.data());
    return out;
}

struct Sha256Stream {
    EVP_MD_CTX* ctx;
    Sha256Stream() : ctx(EVP_MD_CTX_new()) {
        EVP_DigestInit_ex(ctx, EVP_sha256(), nullptr);
    }
    ~Sha256Stream() { EVP_MD_CTX_free(ctx); }
    Sha256Stream(const Sha256Stream&) = delete;
    Sha256Stream& operator=(const Sha256Stream&) = delete;

    void update(const void* p, size_t n) { EVP_DigestUpdate(ctx, p, n); }
    void update_str(const std::string& s) {
        uint32_t len = (uint32_t)s.size();
        uint8_t be[4] = {(uint8_t)(len >> 24), (uint8_t)(len >> 16), (uint8_t)(len >> 8), (uint8_t)len};
        update(be, 4);
        update(s.data(), s.size());
    }
    void update_u32(uint32_t v) {
        uint8_t be[4] = {(uint8_t)(v >> 24), (uint8_t)(v >> 16), (uint8_t)(v >> 8), (uint8_t)v};
        update(be, 4);
    }
    Digest final_digest() {
        Digest out;
        unsigned int len = 32;
        EVP_DigestFinal_ex(ctx, out.data(), &len);
        return out;
    }
    Digest peek_digest() const {
        EVP_MD_CTX* copy = EVP_MD_CTX_new();
        EVP_MD_CTX_copy_ex(copy, ctx);
        Digest out;
        unsigned int len = 32;
        EVP_DigestFinal_ex(copy, out.data(), &len);
        EVP_MD_CTX_free(copy);
        return out;
    }
};

// Domain-separated SHA-256 RO matching ScalePSI38 naming convention
inline Digest ro_hash(const Digest& sid, uint32_t slot, const char* purpose, char role,
                      const void* data1, size_t len1,
                      const void* data2 = nullptr, size_t len2 = 0) {
    Sha256Stream s;
    s.update("ScalePSI38", 10);
    s.update(sid.data(), 32);
    s.update_u32(slot);
    s.update(purpose, std::strlen(purpose));
    s.update(&role, 1);
    if (data1 && len1) s.update(data1, len1);
    if (data2 && len2) s.update(data2, len2);
    return s.final_digest();
}

// Fast hardware AES-NI fixed-key CCR/PRG (standard in Ferret/EMP/libOTe)
struct Aes128Key {
    __m128i rk[11];

    static inline __m128i aes_assist(__m128i temp1, __m128i temp2) {
        temp2 = _mm_shuffle_epi32(temp2, 0xff);
        __m128i temp3 = _mm_slli_si128(temp1, 0x4);
        temp1 = _mm_xor_si128(temp1, temp3);
        temp3 = _mm_slli_si128(temp3, 0x4);
        temp1 = _mm_xor_si128(temp1, temp3);
        temp3 = _mm_slli_si128(temp3, 0x4);
        temp1 = _mm_xor_si128(temp1, temp3);
        return _mm_xor_si128(temp1, temp2);
    }

    void set_key(__m128i key) {
        rk[0] = key;
        rk[1]  = aes_assist(rk[0], _mm_aeskeygenassist_si128(rk[0], 0x01));
        rk[2]  = aes_assist(rk[1], _mm_aeskeygenassist_si128(rk[1], 0x02));
        rk[3]  = aes_assist(rk[2], _mm_aeskeygenassist_si128(rk[2], 0x04));
        rk[4]  = aes_assist(rk[3], _mm_aeskeygenassist_si128(rk[3], 0x08));
        rk[5]  = aes_assist(rk[4], _mm_aeskeygenassist_si128(rk[4], 0x10));
        rk[6]  = aes_assist(rk[5], _mm_aeskeygenassist_si128(rk[5], 0x20));
        rk[7]  = aes_assist(rk[6], _mm_aeskeygenassist_si128(rk[6], 0x40));
        rk[8]  = aes_assist(rk[7], _mm_aeskeygenassist_si128(rk[7], 0x80));
        rk[9]  = aes_assist(rk[8], _mm_aeskeygenassist_si128(rk[8], 0x1b));
        rk[10] = aes_assist(rk[9], _mm_aeskeygenassist_si128(rk[9], 0x36));
    }

    inline __m128i enc(__m128i x) const {
        x = _mm_xor_si128(x, rk[0]);
        x = _mm_aesenc_si128(x, rk[1]);
        x = _mm_aesenc_si128(x, rk[2]);
        x = _mm_aesenc_si128(x, rk[3]);
        x = _mm_aesenc_si128(x, rk[4]);
        x = _mm_aesenc_si128(x, rk[5]);
        x = _mm_aesenc_si128(x, rk[6]);
        x = _mm_aesenc_si128(x, rk[7]);
        x = _mm_aesenc_si128(x, rk[8]);
        x = _mm_aesenc_si128(x, rk[9]);
        return _mm_aesenclast_si128(x, rk[10]);
    }

    // 4-way pipelined AES-128 CTR block encryption for maximum throughput
    inline void enc4(__m128i& b0, __m128i& b1, __m128i& b2, __m128i& b3) const {
        b0 = _mm_xor_si128(b0, rk[0]); b1 = _mm_xor_si128(b1, rk[0]);
        b2 = _mm_xor_si128(b2, rk[0]); b3 = _mm_xor_si128(b3, rk[0]);
        for (int r = 1; r <= 9; ++r) {
            b0 = _mm_aesenc_si128(b0, rk[r]); b1 = _mm_aesenc_si128(b1, rk[r]);
            b2 = _mm_aesenc_si128(b2, rk[r]); b3 = _mm_aesenc_si128(b3, rk[r]);
        }
        b0 = _mm_aesenclast_si128(b0, rk[10]); b1 = _mm_aesenclast_si128(b1, rk[10]);
        b2 = _mm_aesenclast_si128(b2, rk[10]); b3 = _mm_aesenclast_si128(b3, rk[10]);
    }

    // 8-way pipelined AES-128 for peak ILP on Alder Lake / i7-12700H
    inline void enc8(__m128i b[8]) const {
        for (int i = 0; i < 8; ++i) b[i] = _mm_xor_si128(b[i], rk[0]);
        for (int r = 1; r <= 9; ++r) {
            for (int i = 0; i < 8; ++i) b[i] = _mm_aesenc_si128(b[i], rk[r]);
        }
        for (int i = 0; i < 8; ++i) b[i] = _mm_aesenclast_si128(b[i], rk[10]);
    }

    // Expand `bytes` of PRG output from counter base `tweak` into `dst` (overwrite)
    inline void expand_bytes(uint64_t tweak_hi, uint64_t ctr_base, uint8_t* dst, size_t bytes) const {
        size_t blocks = bytes / 16;
        size_t i = 0;
        for (; i + 8 <= blocks; i += 8) {
            __m128i b[8];
            for (int k = 0; k < 8; ++k)
                b[k] = _mm_set_epi64x((long long)tweak_hi, (long long)(ctr_base + i + k));
            enc8(b);
            for (int k = 0; k < 8; ++k)
                _mm_storeu_si128(reinterpret_cast<__m128i*>(dst + (i + k) * 16), b[k]);
        }
        for (; i < blocks; ++i) {
            __m128i x = _mm_set_epi64x((long long)tweak_hi, (long long)(ctr_base + i));
            _mm_storeu_si128(reinterpret_cast<__m128i*>(dst + i * 16), enc(x));
        }
        size_t rem = bytes & 15;
        if (rem) {
            __m128i x = _mm_set_epi64x((long long)tweak_hi, (long long)(ctr_base + blocks));
            uint8_t tmp[16];
            _mm_storeu_si128(reinterpret_cast<__m128i*>(tmp), enc(x));
            std::memcpy(dst + blocks * 16, tmp, rem);
        }
    }

    // Expand and XOR directly into `dst` (no temporary allocation!)
    inline void expand_xor(uint64_t tweak_hi, uint64_t ctr_base, uint8_t* dst, size_t bytes) const {
        size_t blocks = bytes / 16;
        size_t i = 0;
        for (; i + 8 <= blocks; i += 8) {
            __m128i b[8];
            for (int k = 0; k < 8; ++k)
                b[k] = _mm_set_epi64x((long long)tweak_hi, (long long)(ctr_base + i + k));
            enc8(b);
            for (int k = 0; k < 8; ++k) {
                __m128i cur = _mm_loadu_si128(reinterpret_cast<const __m128i*>(dst + (i + k) * 16));
                _mm_storeu_si128(reinterpret_cast<__m128i*>(dst + (i + k) * 16), _mm_xor_si128(cur, b[k]));
            }
        }
        for (; i < blocks; ++i) {
            __m128i x = _mm_set_epi64x((long long)tweak_hi, (long long)(ctr_base + i));
            __m128i cur = _mm_loadu_si128(reinterpret_cast<const __m128i*>(dst + i * 16));
            _mm_storeu_si128(reinterpret_cast<__m128i*>(dst + i * 16), _mm_xor_si128(cur, enc(x)));
        }
        size_t rem = bytes & 15;
        if (rem) {
            __m128i x = _mm_set_epi64x((long long)tweak_hi, (long long)(ctr_base + blocks));
            uint8_t tmp[16];
            _mm_storeu_si128(reinterpret_cast<__m128i*>(tmp), enc(x));
            for (size_t j = 0; j < rem; ++j) dst[blocks * 16 + j] ^= tmp[j];
        }
    }
};

// Fixed-key AES-128 for Davies-Meyer CCR hash: H(x, tweak) = AES_K(x ^ tweak) ^ x
struct FixedAesCcr {
    Aes128Key aes;
    FixedAesCcr() {
        // Fixed nothing-up-my-sleeve key
        aes.set_key(_mm_set_epi64x(0x243f6a8885a308d3ULL, 0x13198a2e03707344ULL));
    }
    static const FixedAesCcr& instance() {
        static FixedAesCcr inst;
        return inst;
    }
    inline GF128 hash_node(GF128 seed, uint64_t tweak_hi, uint64_t tweak_lo) const {
        __m128i s = _mm_set_epi64x((long long)seed.hi, (long long)seed.lo);
        __m128i t = _mm_set_epi64x((long long)tweak_hi, (long long)tweak_lo);
        __m128i m = _mm_xor_si128(s, t);
        __m128i o = _mm_xor_si128(aes.enc(m), m);
        GF128 out;
        _mm_storeu_si128(reinterpret_cast<__m128i*>(&out), o);
        return out;
    }

    // Zero-key-schedule fixed-key Davies-Meyer PRG expansion (standard in Ferret/EMP-toolkit)
    inline void expand_leaf(GF128 seed, uint64_t tweak_hi, uint64_t ctr_base, uint8_t* dst, size_t bytes) const {
        __m128i s = _mm_set_epi64x((long long)seed.hi, (long long)seed.lo);
        size_t blocks = bytes / 16;
        size_t i = 0;
        for (; i + 4 <= blocks; i += 4) {
            __m128i m0 = _mm_xor_si128(s, _mm_set_epi64x((long long)tweak_hi, (long long)(ctr_base + i)));
            __m128i m1 = _mm_xor_si128(s, _mm_set_epi64x((long long)tweak_hi, (long long)(ctr_base + i + 1)));
            __m128i m2 = _mm_xor_si128(s, _mm_set_epi64x((long long)tweak_hi, (long long)(ctr_base + i + 2)));
            __m128i m3 = _mm_xor_si128(s, _mm_set_epi64x((long long)tweak_hi, (long long)(ctr_base + i + 3)));
            __m128i c0 = m0, c1 = m1, c2 = m2, c3 = m3;
            aes.enc4(c0, c1, c2, c3);
            _mm_storeu_si128(reinterpret_cast<__m128i*>(dst + (i + 0) * 16), _mm_xor_si128(c0, m0));
            _mm_storeu_si128(reinterpret_cast<__m128i*>(dst + (i + 1) * 16), _mm_xor_si128(c1, m1));
            _mm_storeu_si128(reinterpret_cast<__m128i*>(dst + (i + 2) * 16), _mm_xor_si128(c2, m2));
            _mm_storeu_si128(reinterpret_cast<__m128i*>(dst + (i + 3) * 16), _mm_xor_si128(c3, m3));
        }
        for (; i < blocks; ++i) {
            __m128i m = _mm_xor_si128(s, _mm_set_epi64x((long long)tweak_hi, (long long)(ctr_base + i)));
            _mm_storeu_si128(reinterpret_cast<__m128i*>(dst + i * 16), _mm_xor_si128(aes.enc(m), m));
        }
        size_t rem = bytes & 15;
        if (rem) {
            __m128i m = _mm_xor_si128(s, _mm_set_epi64x((long long)tweak_hi, (long long)(ctr_base + blocks)));
            uint8_t tmp[16];
            _mm_storeu_si128(reinterpret_cast<__m128i*>(tmp), _mm_xor_si128(aes.enc(m), m));
            std::memcpy(dst + blocks * 16, tmp, rem);
        }
    }
};

// Expand a 32-byte seed into `n` bytes using AES-CTR (256-bit -> 128-bit key + 64-bit nonce)
inline void expand_from_seed(const Digest& seed, uint64_t domain, uint8_t* dst, size_t n) {
    Aes128Key aes;
    __m128i k = _mm_loadu_si128(reinterpret_cast<const __m128i*>(seed.data()));
    uint64_t hi;
    std::memcpy(&hi, seed.data() + 16, 8);
    aes.set_key(k);
    aes.expand_bytes(hi ^ domain, 0, dst, n);
}

inline std::vector<GF128> expand_gf128_from_seed(const Digest& seed, uint64_t domain, size_t count) {
    std::vector<GF128> out(count);
    expand_from_seed(seed, domain, reinterpret_cast<uint8_t*>(out.data()), count * 16);
    return out;
}

// Fast P-256 PVW Base OT (Section 3.1 of ScalePSI paper)
// S holds 208 choice bits x_i, sends (B_i, C'_i) = (P^{r_i} T_1^{x_i}, h^{r_i} T_2^{x_i}) (66 bytes each)
// R samples alpha_i, beta_i, sends Z_i = P^{alpha_i} h^{beta_i} (33 bytes) + row correction C_i
struct P256Context {
    EC_GROUP* group;
    BIGNUM* order;
    EC_POINT* h;
    EC_POINT* T1;
    EC_POINT* T2;

    P256Context(const Digest& crs_seed) {
        group = EC_GROUP_new_by_curve_name(NID_X9_62_prime256v1);
        order = BN_new();
        BN_CTX* ctx = BN_CTX_new();
        EC_GROUP_get_order(group, order, ctx);

        auto hash_to_point = [&](uint64_t tag) -> EC_POINT* {
            EC_POINT* pt = EC_POINT_new(group);
            for (uint64_t ctr = 0; ctr < 1024; ++ctr) {
                uint8_t buf[48];
                std::memcpy(buf, crs_seed.data(), 32);
                std::memcpy(buf + 32, &tag, 8);
                std::memcpy(buf + 40, &ctr, 8);
                Digest d = sha256_bytes(buf, 48);
                uint8_t comp[33];
                comp[0] = (d[0] & 1) ? 0x03 : 0x02;
                std::memcpy(comp + 1, d.data(), 32);
                if (EC_POINT_oct2point(group, pt, comp, 33, ctx) == 1 &&
                    !EC_POINT_is_at_infinity(group, pt)) {
                    return pt;
                }
            }
            throw std::runtime_error("hash_to_point failed");
        };
        h  = hash_to_point(1);
        T1 = hash_to_point(2);
        T2 = hash_to_point(3);
        BN_CTX_free(ctx);
    }

    ~P256Context() {
        EC_POINT_free(h);
        EC_POINT_free(T1);
        EC_POINT_free(T2);
        BN_free(order);
        EC_GROUP_free(group);
    }

    static void point_to_33(const EC_GROUP* g, const EC_POINT* pt, uint8_t out[33], BN_CTX* ctx) {
        size_t len = EC_POINT_point2oct(g, pt, POINT_CONVERSION_COMPRESSED, out, 33, ctx);
        if (len != 33) throw std::runtime_error("point2oct failed");
    }

    static void point_from_33(const EC_GROUP* g, EC_POINT* pt, const uint8_t in[33], BN_CTX* ctx) {
        if (EC_POINT_oct2point(g, pt, in, 33, ctx) != 1)
            throw std::runtime_error("Invalid P-256 point received");
    }

    static BIGNUM* rand_scalar(const BIGNUM* ord) {
        BIGNUM* r = BN_new();
        do {
            BN_rand_range(r, ord);
        } while (BN_is_zero(r));
        return r;
    }
};

} // namespace scalepsi
