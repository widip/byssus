/* gcc -O2 -fcf-protection=none -fno-asynchronous-unwind-tables -fno-stack-protector -S loops.c */
#include <stddef.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static uint64_t mix(uint64_t a, uint64_t b) { u128 r = (u128)a * b; return (uint64_t)r ^ (uint64_t)(r >> 64); }
uint64_t sum(const uint64_t *p, size_t n) { uint64_t s = 0; while (n) { s += *p++; n--; } return s; }
uint64_t lanes(const uint64_t *p, size_t n) {
    uint64_t a = 1, b = 2, c = 3, d = 4, e = 5;
    do { a = mix(a ^ p[0], p[1]); b = mix(b ^ p[2], p[3]); c = mix(c ^ p[4], p[5]); d = mix(d ^ p[6], p[7]); e = mix(e ^ p[8], p[9]); p += 10; n--; } while (n);
    return a ^ b ^ c ^ d ^ e;
}
uint64_t turned(const uint64_t *p, size_t n) {
    uint64_t own[4] = {p[0], p[1], p[2], p[3]}, s = 0;
    do { s = s * 31 + own[n & 3]; } while (--n);
    return s;
}
uint64_t list(const uint64_t *p) { uint64_t s = 0; while (p) { s += p[1]; p = (const uint64_t *)p[0]; } return s; }
