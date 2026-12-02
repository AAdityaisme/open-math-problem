// Referee search for collisions f(f) = g(g), f != g monic of degree n over F_2.
// usage: search n [passbits] [mode]
// Every monic f of degree n is fingerprinted by fp(f) = f(f(a)) computed in the ring
// R = F_2[x]/(x^64+x^4+x^3+x+1) at a fixed point a.  Evaluation at a is a ring homomorphism, so
// f(f) = g(g) implies fp(f) = fp(g): no true collision can be missed.  Every pair with equal
// fingerprints is then checked exactly by composing the polynomials as bit vectors.
// mode 1 replaces the fingerprint by its low 3 bits (huge groups): a self-test that the exact
// check alone finds the same collisions, only usable for small n.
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
static inline uint64_t evalf(uint64_t low, uint64_t y) {
  uint64_t acc = 1;
  for (int i = n - 1; i >= 0; i--) acc = gfmul(acc, y) ^ ((low >> i) & 1);
  return acc;
}
static const uint64_t A0 = 0x9E3779B97F4A7C15ULL;
static inline uint64_t fp(uint64_t low) { return evalf(low, evalf(low, A0)); }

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
int main(int argc, char **argv) {
  n = atoi(argv[1]);
  int pb = argc > 2 ? atoi(argv[2]) : 0, mode = argc > 3 ? atoi(argv[3]) : 0;
  if (n < 2 || n > 32 || n * n + n >= 64 * W) return 2;
  uint64_t tot = 1ULL << n, npass = 1ULL << pb;
  uint64_t groups = 0, fpPairs = 0, truePairs = 0, trivial = 0, nontrivial = 0, spurious = 0, maxgroup = 0;
  int nt = omp_get_max_threads();
  for (uint64_t pass = 0; pass < npass; pass++) {
    uint64_t *cnt = calloc(nt, sizeof(uint64_t));
    #pragma omp parallel
    {
      int me = omp_get_thread_num(); uint64_t c = 0;
      #pragma omp for schedule(static)
      for (uint64_t low = 0; low < tot; low++) {
        uint64_t h = fp(low); if (mode == 1) h &= 7;
        if (pb == 0 || (h >> (64 - pb)) == pass) c++;
      }
      cnt[me] = c;
    }
    uint64_t m = 0; uint64_t *off = calloc(nt + 1, sizeof(uint64_t));
    for (int i = 0; i < nt; i++) { off[i] = m; m += cnt[i]; }
    ent *E = malloc((m + 1) * sizeof(ent));
    if (!E) { fprintf(stderr, "malloc failed\n"); return 3; }
    #pragma omp parallel
    {
      int me = omp_get_thread_num(); uint64_t p = off[me];
      #pragma omp for schedule(static)
      for (uint64_t low = 0; low < tot; low++) {
        uint64_t h = fp(low); if (mode == 1) h &= 7;
        if (pb == 0 || (h >> (64 - pb)) == pass) { E[p].h = h; E[p].id = (uint32_t)low; p++; }
      }
    }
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
          else { nontrivial++; printf("NONTRIVIAL n=%d f_low=%x g_low=%x\n", n, E[a].id, E[b].id); fflush(stdout); }
        }
        free(C);
      }
      i = j;
    }
    free(E); free(cnt); free(off);
    if (npass > 1) { fprintf(stderr, "pass %llu/%llu done, entries %llu\n", (unsigned long long)pass + 1, (unsigned long long)npass, (unsigned long long)m); }
  }
  uint64_t expect = (n % 2 == 0) ? (1ULL << (n / 2 - 1)) : 0;
  printf("n=%d polys=%llu fingerprint-groups=%llu maxgroup=%llu fp-equal-pairs=%llu exact-collision-pairs=%llu "
         "of-form-g=f+1=%llu (conjecture predicts %llu) other=%llu spurious=%llu\n",
         n, (unsigned long long)tot, (unsigned long long)groups, (unsigned long long)maxgroup,
         (unsigned long long)fpPairs, (unsigned long long)truePairs, (unsigned long long)trivial,
         (unsigned long long)expect, (unsigned long long)nontrivial, (unsigned long long)spurious);
  return 0;
}
