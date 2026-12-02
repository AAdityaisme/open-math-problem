// Faster version of search.c (same method, same output line) for n = 28 and n = 32.
// usage: search2 n passbits
// Fingerprint fp(f) = f(f(a)) in R = F_2[x]/(x^64+x^4+x^3+x+1); f(f) = g(g) forces fp(f) = fp(g),
// so no collision can be missed; all pairs with equal fingerprints are then compared exactly.
// Differences from search.c: f(a) from two lookup tables, f(y) by four interleaved Horner chains,
// one sweep per pass, 256 sub-buckets sorted in parallel.  Checked against search.c for n <= 24.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <immintrin.h>
#include <omp.h>

static int n;
static inline uint64_t gfmul(uint64_t a, uint64_t b) {
  __m128i x = _mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)a), _mm_cvtsi64_si128((long long)b), 0);
  uint64_t lo = (uint64_t)_mm_cvtsi128_si64(x), hi = (uint64_t)_mm_extract_epi64(x, 1);
  __m128i t = _mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)hi), _mm_cvtsi64_si128(0x1B), 0);
  uint64_t tlo = (uint64_t)_mm_cvtsi128_si64(t), thi = (uint64_t)_mm_extract_epi64(t, 1);
  __m128i t2 = _mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)thi), _mm_cvtsi64_si128(0x1B), 0);
  return lo ^ tlo ^ (uint64_t)_mm_cvtsi128_si64(t2);
}
static const uint64_t A0 = 0x9E3779B97F4A7C15ULL;
static uint64_t TL[65536], TH[65536], AN;
static int steps;
static inline uint64_t fp(uint64_t low) {
  uint64_t f = low | (1ULL << n);
  uint64_t y = AN ^ TL[low & 65535] ^ TH[(low >> 16) & 65535];
  uint64_t y2 = gfmul(y, y), y3 = gfmul(y2, y), z = gfmul(y2, y2);
  uint64_t a0 = 0, a1 = 0, a2 = 0, a3 = 0;
  for (int i = steps; i >= 0; i--) {
    a0 = gfmul(a0, z) ^ ((f >> (4 * i)) & 1);
    a1 = gfmul(a1, z) ^ ((f >> (4 * i + 1)) & 1);
    a2 = gfmul(a2, z) ^ ((f >> (4 * i + 2)) & 1);
    a3 = gfmul(a3, z) ^ ((f >> (4 * i + 3)) & 1);
  }
  return a0 ^ gfmul(a1, y) ^ gfmul(a2, y2) ^ gfmul(a3, y3);
}
#define W 20
typedef struct { uint64_t w[W]; } big;
static void compose(uint64_t low, big *out) {
  big acc; memset(&acc, 0, sizeof acc); acc.w[0] = 1;
  uint64_t f = low | (1ULL << n);
  for (int k = n - 1; k >= 0; k--) {
    big nw; memset(&nw, 0, sizeof nw);
    for (int b = 0; b <= n; b++) if ((f >> b) & 1) {
      for (int i = 0; i < W; i++) {
        nw.w[i] ^= acc.w[i] << b;
        if (b && i + 1 < W) nw.w[i + 1] ^= acc.w[i] >> (64 - b);
      }
    }
    nw.w[0] ^= (low >> k) & 1;
    acc = nw;
  }
  *out = acc;
}
typedef struct __attribute__((packed)) { uint64_t h; uint32_t id; } ent;
static int cmp(const void *a, const void *b) {
  const ent *x = a, *y = b;
  if (x->h != y->h) return x->h < y->h ? -1 : 1;
  return x->id < y->id ? -1 : (x->id > y->id);
}
typedef struct { ent *p; uint64_t len, cap; } vec;
int main(int argc, char **argv) {
  n = atoi(argv[1]);
  int pb = argc > 2 ? atoi(argv[2]) : 0;
  if (n < 2 || n > 32 || n * n + n >= 64 * W || pb > 24) return 2;
  steps = n / 4;
  uint64_t pw[33]; pw[0] = 1; for (int i = 1; i <= 32; i++) pw[i] = gfmul(pw[i - 1], A0);
  for (uint32_t v = 0; v < 65536; v++) {
    uint64_t l = 0, h = 0;
    for (int i = 0; i < 16; i++) if ((v >> i) & 1) { l ^= pw[i]; h ^= pw[i + 16]; }
    TL[v] = l; TH[v] = h;
  }
  AN = pw[n];
  uint64_t tot = 1ULL << n, npass = 1ULL << pb;
  uint64_t groups = 0, fpPairs = 0, truePairs = 0, trivial = 0, nontrivial = 0, spurious = 0, maxgroup = 0, seen = 0;
  int nt = omp_get_max_threads();
  vec *V = calloc((size_t)nt * 256, sizeof(vec));
  for (uint64_t pass = 0; pass < npass; pass++) {
    for (int i = 0; i < nt * 256; i++) V[i].len = 0;
    #pragma omp parallel
    {
      vec *my = V + (size_t)omp_get_thread_num() * 256;
      #pragma omp for schedule(static)
      for (uint64_t low = 0; low < tot; low++) {
        uint64_t h = fp(low);
        if (pb && (h >> (64 - pb)) != pass) continue;
        vec *v = my + ((h >> (56 - pb)) & 255);
        if (v->len == v->cap) {
          v->cap = v->cap ? v->cap * 2 : 1024;
          v->p = realloc(v->p, v->cap * sizeof(ent));
          if (!v->p) { fprintf(stderr, "realloc failed\n"); exit(3); }
        }
        v->p[v->len].h = h; v->p[v->len].id = (uint32_t)low; v->len++;
      }
    }
    #pragma omp parallel for schedule(dynamic) reduction(+:groups,fpPairs,truePairs,trivial,nontrivial,spurious,seen) reduction(max:maxgroup)
    for (int sub = 0; sub < 256; sub++) {
      uint64_t m = 0;
      for (int t = 0; t < nt; t++) m += V[(size_t)t * 256 + sub].len;
      ent *E = malloc((m + 1) * sizeof(ent));
      if (!E) { fprintf(stderr, "malloc failed\n"); exit(3); }
      uint64_t o = 0;
      for (int t = 0; t < nt; t++) { vec *v = &V[(size_t)t * 256 + sub]; memcpy(E + o, v->p, v->len * sizeof(ent)); o += v->len; }
      seen += m;
      qsort(E, m, sizeof(ent), cmp);
      for (uint64_t i = 0; i < m;) {
        uint64_t j = i; while (j < m && E[j].h == E[i].h) j++;
        groups++;
        if (j - i > maxgroup) maxgroup = j - i;
        if (j - i > 1) {
          big *C = malloc((j - i) * sizeof(big));
          for (uint64_t a = i; a < j; a++) compose(E[a].id, &C[a - i]);
          for (uint64_t a = i; a < j; a++) for (uint64_t b = a + 1; b < j; b++) {
            fpPairs++;
            if (memcmp(&C[a - i], &C[b - i], sizeof(big)) != 0) { spurious++; continue; }
            truePairs++;
            if ((E[a].id ^ E[b].id) == 1) trivial++;
            else {
              nontrivial++;
              #pragma omp critical
              { printf("NONTRIVIAL n=%d f_low=%x g_low=%x\n", n, E[a].id, E[b].id); fflush(stdout); }
            }
          }
          free(C);
        }
        i = j;
      }
      free(E);
    }
    if (npass > 1) fprintf(stderr, "pass %llu/%llu done, polys seen so far %llu\n", (unsigned long long)pass + 1, (unsigned long long)npass, (unsigned long long)seen);
  }
  uint64_t expect = (n % 2 == 0) ? (1ULL << (n / 2 - 1)) : 0;
  printf("n=%d polys=%llu (bucketed %llu) fingerprint-groups=%llu maxgroup=%llu fp-equal-pairs=%llu exact-collision-pairs=%llu "
         "of-form-g=f+1=%llu (conjecture predicts %llu) other=%llu spurious=%llu\n",
         n, (unsigned long long)tot, (unsigned long long)seen, (unsigned long long)groups, (unsigned long long)maxgroup,
         (unsigned long long)fpPairs, (unsigned long long)truePairs, (unsigned long long)trivial,
         (unsigned long long)expect, (unsigned long long)nontrivial, (unsigned long long)spurious);
  return 0;
}
