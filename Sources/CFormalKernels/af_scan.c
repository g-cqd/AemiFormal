#include "aemi_formal_kernels.h"

#if defined(__aarch64__) || defined(_M_ARM64)
#include <arm_neon.h>
#define AF_USE_NEON 1
#elif defined(__x86_64__) && defined(__AVX2__)
#include <immintrin.h>
#define AF_USE_AVX2 1
#endif

int af_active_simd_backend(void) {
#if defined(AF_USE_NEON)
    return 1;
#elif defined(AF_USE_AVX2)
    return 2;
#else
    return 0;
#endif
}

static inline int af_is_ws(uint8_t b) {
    return b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D;
}

static inline int af_is_ident_cont(uint8_t b) {
    return (b >= 'A' && b <= 'Z') || (b >= 'a' && b <= 'z') || (b >= '0' && b <= '9') || b == '_';
}

#if defined(AF_USE_NEON)
/* Produces a 64-bit mask with 4 bits per byte lane (0xF when lane == 0xFF, 0x0 when 0x00). */
static inline uint64_t af_neon_movemask4(uint8x16_t mask) {
    uint8x8_t narrowed = vshrn_n_u16(vreinterpretq_u16_u8(mask), 4);
    return vget_lane_u64(vreinterpret_u64_u8(narrowed), 0);
}
#endif

size_t af_find_newlines_scalar(const uint8_t *bytes, size_t len, size_t *out_starts, size_t out_cap) {
    if (bytes == NULL || len == 0) {
        return 0;
    }
    size_t count = 0;
    for (size_t i = 0; i < len; ++i) {
        if (bytes[i] == 0x0A) {
            if (out_starts != NULL && count < out_cap) {
                out_starts[count] = i + 1;
            }
            count += 1;
        }
    }
    return count;
}

size_t af_find_newlines(const uint8_t *bytes, size_t len, size_t *out_starts, size_t out_cap) {
    if (bytes == NULL || len == 0) {
        return 0;
    }
    size_t i = 0;
    size_t count = 0;
#if defined(AF_USE_NEON)
    const uint8x16_t lf = vdupq_n_u8(0x0A);
    while (i + 16 <= len) {
        uint8x16_t chunk = vld1q_u8(bytes + i);
        uint64_t bits = af_neon_movemask4(vceqq_u8(chunk, lf));
        while (bits != 0) {
            unsigned lane = (unsigned)(__builtin_ctzll(bits) >> 2);
            if (out_starts != NULL && count < out_cap) {
                out_starts[count] = i + lane + 1;
            }
            count += 1;
            bits &= ~(0xFULL << (lane * 4));
        }
        i += 16;
    }
#elif defined(AF_USE_AVX2)
    const __m256i lf = _mm256_set1_epi8(0x0A);
    while (i + 32 <= len) {
        __m256i chunk = _mm256_loadu_si256((const __m256i *)(const void *)(bytes + i));
        uint32_t mask = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(chunk, lf));
        while (mask != 0) {
            unsigned lane = (unsigned)__builtin_ctz(mask);
            if (out_starts != NULL && count < out_cap) {
                out_starts[count] = i + lane + 1;
            }
            count += 1;
            mask &= mask - 1;
        }
        i += 32;
    }
#endif
    for (; i < len; ++i) {
        if (bytes[i] == 0x0A) {
            if (out_starts != NULL && count < out_cap) {
                out_starts[count] = i + 1;
            }
            count += 1;
        }
    }
    return count;
}

size_t af_skip_ws_scalar(const uint8_t *bytes, size_t len, size_t start) {
    if (bytes == NULL || start >= len) {
        return start < len ? start : len;
    }
    size_t i = start;
    while (i < len && af_is_ws(bytes[i])) {
        i += 1;
    }
    return i;
}

size_t af_skip_ws(const uint8_t *bytes, size_t len, size_t start) {
    if (bytes == NULL || start >= len) {
        return start < len ? start : len;
    }
    size_t i = start;
#if defined(AF_USE_NEON)
    const uint8x16_t sp = vdupq_n_u8(0x20);
    const uint8x16_t tab = vdupq_n_u8(0x09);
    const uint8x16_t lf = vdupq_n_u8(0x0A);
    const uint8x16_t cr = vdupq_n_u8(0x0D);
    while (i + 16 <= len) {
        uint8x16_t c = vld1q_u8(bytes + i);
        uint8x16_t is_ws = vorrq_u8(
            vorrq_u8(vceqq_u8(c, sp), vceqq_u8(c, tab)),
            vorrq_u8(vceqq_u8(c, lf), vceqq_u8(c, cr))
        );
        uint64_t non_ws = af_neon_movemask4(vmvnq_u8(is_ws));
        if (non_ws != 0) {
            return i + (size_t)(__builtin_ctzll(non_ws) >> 2);
        }
        i += 16;
    }
#elif defined(AF_USE_AVX2)
    const __m256i sp = _mm256_set1_epi8(0x20);
    const __m256i tab = _mm256_set1_epi8(0x09);
    const __m256i lf = _mm256_set1_epi8(0x0A);
    const __m256i cr = _mm256_set1_epi8(0x0D);
    while (i + 32 <= len) {
        __m256i c = _mm256_loadu_si256((const __m256i *)(const void *)(bytes + i));
        __m256i is_ws = _mm256_or_si256(
            _mm256_or_si256(_mm256_cmpeq_epi8(c, sp), _mm256_cmpeq_epi8(c, tab)),
            _mm256_or_si256(_mm256_cmpeq_epi8(c, lf), _mm256_cmpeq_epi8(c, cr))
        );
        uint32_t non_ws = ~(uint32_t)_mm256_movemask_epi8(is_ws);
        if (non_ws != 0) {
            return i + (size_t)__builtin_ctz(non_ws);
        }
        i += 32;
    }
#endif
    while (i < len && af_is_ws(bytes[i])) {
        i += 1;
    }
    return i;
}

size_t af_scan_ident_scalar(const uint8_t *bytes, size_t len, size_t start) {
    if (bytes == NULL || start >= len) {
        return start < len ? start : len;
    }
    size_t i = start;
    while (i < len && af_is_ident_cont(bytes[i])) {
        i += 1;
    }
    return i;
}

size_t af_scan_ident(const uint8_t *bytes, size_t len, size_t start) {
    if (bytes == NULL || start >= len) {
        return start < len ? start : len;
    }
    size_t i = start;
#if defined(AF_USE_NEON)
    const uint8x16_t lo_a = vdupq_n_u8('a');
    const uint8x16_t hi_z = vdupq_n_u8('z');
    const uint8x16_t lo_A = vdupq_n_u8('A');
    const uint8x16_t hi_Z = vdupq_n_u8('Z');
    const uint8x16_t lo_0 = vdupq_n_u8('0');
    const uint8x16_t hi_9 = vdupq_n_u8('9');
    const uint8x16_t under = vdupq_n_u8('_');
    while (i + 16 <= len) {
        uint8x16_t c = vld1q_u8(bytes + i);
        uint8x16_t lower = vandq_u8(vcgeq_u8(c, lo_a), vcleq_u8(c, hi_z));
        uint8x16_t upper = vandq_u8(vcgeq_u8(c, lo_A), vcleq_u8(c, hi_Z));
        uint8x16_t digit = vandq_u8(vcgeq_u8(c, lo_0), vcleq_u8(c, hi_9));
        uint8x16_t ok = vorrq_u8(vorrq_u8(lower, upper), vorrq_u8(digit, vceqq_u8(c, under)));
        uint64_t bad = af_neon_movemask4(vmvnq_u8(ok));
        if (bad != 0) {
            return i + (size_t)(__builtin_ctzll(bad) >> 2);
        }
        i += 16;
    }
#elif defined(AF_USE_AVX2)
    /* Unsigned range check via signed bias (-128): (c ^ 0x80) in [lo^0x80 .. hi^0x80]. */
    const __m256i bias = _mm256_set1_epi8((char)0x80);
    const __m256i a_m1 = _mm256_set1_epi8((char)(('a' - 1) ^ 0x80));
    const __m256i z_p1 = _mm256_set1_epi8((char)(('z' + 1) ^ 0x80));
    const __m256i A_m1 = _mm256_set1_epi8((char)(('A' - 1) ^ 0x80));
    const __m256i Z_p1 = _mm256_set1_epi8((char)(('Z' + 1) ^ 0x80));
    const __m256i d0_m1 = _mm256_set1_epi8((char)(('0' - 1) ^ 0x80));
    const __m256i d9_p1 = _mm256_set1_epi8((char)(('9' + 1) ^ 0x80));
    const __m256i under = _mm256_set1_epi8('_');
    while (i + 32 <= len) {
        __m256i c = _mm256_loadu_si256((const __m256i *)(const void *)(bytes + i));
        __m256i cb = _mm256_xor_si256(c, bias);
        __m256i lower = _mm256_and_si256(_mm256_cmpgt_epi8(cb, a_m1), _mm256_cmpgt_epi8(z_p1, cb));
        __m256i upper = _mm256_and_si256(_mm256_cmpgt_epi8(cb, A_m1), _mm256_cmpgt_epi8(Z_p1, cb));
        __m256i digit = _mm256_and_si256(_mm256_cmpgt_epi8(cb, d0_m1), _mm256_cmpgt_epi8(d9_p1, cb));
        __m256i ok = _mm256_or_si256(_mm256_or_si256(lower, upper), _mm256_or_si256(digit, _mm256_cmpeq_epi8(c, under)));
        uint32_t bad = ~(uint32_t)_mm256_movemask_epi8(ok);
        if (bad != 0) {
            return i + (size_t)__builtin_ctz(bad);
        }
        i += 32;
    }
#endif
    while (i < len && af_is_ident_cont(bytes[i])) {
        i += 1;
    }
    return i;
}

uint16_t af_match_ctrl16_scalar(const uint8_t *ctrl, uint8_t tag) {
    if (ctrl == NULL) {
        return 0;
    }
    uint16_t mask = 0;
    for (unsigned k = 0; k < 16; ++k) {
        if (ctrl[k] == tag) {
            mask |= (uint16_t)(1U << k);
        }
    }
    return mask;
}

uint16_t af_match_ctrl16(const uint8_t *ctrl, uint8_t tag) {
    if (ctrl == NULL) {
        return 0;
    }
#if defined(AF_USE_NEON)
    static const uint8_t kBitWeights[16] = {
        1, 2, 4, 8, 16, 32, 64, 128,
        1, 2, 4, 8, 16, 32, 64, 128
    };
    uint8x16_t group = vld1q_u8(ctrl);
    uint8x16_t eq = vceqq_u8(group, vdupq_n_u8(tag));
    uint8x16_t bits = vandq_u8(eq, vld1q_u8(kBitWeights));
    uint8_t lo = vaddv_u8(vget_low_u8(bits));
    uint8_t hi = vaddv_u8(vget_high_u8(bits));
    return (uint16_t)((uint16_t)lo | ((uint16_t)hi << 8));
#elif defined(AF_USE_AVX2)
    __m128i group = _mm_loadu_si128((const __m128i *)(const void *)ctrl);
    __m128i eq = _mm_cmpeq_epi8(group, _mm_set1_epi8((char)tag));
    return (uint16_t)_mm_movemask_epi8(eq);
#else
    return af_match_ctrl16_scalar(ctrl, tag);
#endif
}
