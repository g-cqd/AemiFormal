#ifndef AEMI_FORMAL_KERNELS_H
#define AEMI_FORMAL_KERNELS_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct {
    uint64_t lo;
    uint64_t hi;
} af_hash128_t;

/* Active SIMD architecture backend: 0 = scalar, 1 = arm64 neon, 2 = x86_64 avx2. */
int af_active_simd_backend(void);

/* Scans `bytes[0..<len]` for LF (0x0A), writing `offset + 1` into `out_starts[0..<out_cap]`.
 * Returns the total number of newlines found (even when > `out_cap`). */
size_t af_find_newlines(const uint8_t *bytes, size_t len, size_t *out_starts, size_t out_cap);
size_t af_find_newlines_scalar(const uint8_t *bytes, size_t len, size_t *out_starts, size_t out_cap);

/* Advances past ASCII whitespace (' ', '\t', '\n', '\r') starting at `start` in `bytes[0..<len]`. */
size_t af_skip_ws(const uint8_t *bytes, size_t len, size_t start);
size_t af_skip_ws_scalar(const uint8_t *bytes, size_t len, size_t start);

/* Advances past ASCII identifier continuation bytes [A-Za-z0-9_] starting at `start`. */
size_t af_scan_ident(const uint8_t *bytes, size_t len, size_t start);
size_t af_scan_ident_scalar(const uint8_t *bytes, size_t len, size_t start);

/* 16-way SwissTable control-byte match: bit `k` is 1 iff `ctrl[k] == tag` for `0 <= k < 16`. */
uint16_t af_match_ctrl16(const uint8_t *ctrl, uint8_t tag);
uint16_t af_match_ctrl16_scalar(const uint8_t *ctrl, uint8_t tag);

/* Portable, bit-for-bit identical 128-bit fingerprint across NEON, AVX2, and scalar. */
af_hash128_t af_hash128(const uint8_t *bytes, size_t len, uint64_t seed);
af_hash128_t af_hash128_scalar(const uint8_t *bytes, size_t len, uint64_t seed);

#ifdef __cplusplus
}
#endif

#endif
