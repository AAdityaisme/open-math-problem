// Referee search for twisted collisions P o s o P = Q o s o Q over F_2 (Theorem 1 of PROOF.md).
// usage: search_twist N k      all monic P of degree N, all s of degree k (N*k <= 63, N <= 28)
// Fingerprint fp(P) = P(s(P(a))) in R = F_2[x]/(x^64+x^4+x^3+x+1): equal compositions force equal
// fingerprints, so nothing is missed; every pair with equal fingerprints is compared exactly.
// Reports pairs with P - Q not constant, split by whether (P o s)' != 0 (the theorem's hypothesis).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <immintrin.h>
#include <omp.h>

static int N, K;
static inline uint64_t gfmul(uint64_t a, uint64_t b) {
  __m128i x = _mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)a), _mm_cvtsi64_si128((long long)b), 0);
  uint64_t lo = (uint64_t)_mm_cvtsi128_si64(x), hi = (uint64_t)_mm_extract_epi64(x, 1);
  __m128i t = _mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)hi), _mm_cvtsi64_si128(0x1B), 0);
  uint64_t tlo = (uint64_t)_mm_cvtsi128_si64(t), thi = (uint64_t)_mm_extract_epi64(t, 1);
  __m128i t2 = _mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)thi), _mm_cvtsi64_si128(0x1B), 0);
  return lo ^ tlo ^ (uint64_t)_mm_cvtsi128_si64(t2);
}
static inline uint64_t ev(uint64_t f, int d, uint64_t y) {   // f includes its leading bit
  uint64_t acc = 0;
  for (int i = d; i >= 0; i--) acc = gfmul(acc, y) ^ ((f >> i) & 1);
  return acc;
}
static const uint64_t A0 = 0x9E3779B97F4A7C15ULL;
#define W 30
typedef struct { uint64_t w[W]; } big;
static void mulsmall(const big *a, uint64_t g, big *out) {   // out = a * g, g a polynomial of degree <= 63
  big r; memset(&r, 0, sizeof r);
  for (int b = 0; b < 64; b++) if ((g >> b) & 1)
    for (int i = 0; i < W; i++) {
      r.w[i] ^= a->w[i] << b;
      if (b && i + 1 < W) r.w[i + 1] ^= a->w[i] >> (64 - b);
    }
  *out = r;
}
static void compose(uint64_t P, uint64_t s, big *out) {     // P o s o P
  big sp; memset(&sp, 0, sizeof sp);
  for (int i = K; i >= 0; i--) { big t; mulsmall(&sp, P, &t); sp = t; sp.w[0] ^= (s >> i) & 1; }
  uint64_t g = sp.w[0];                                       // deg(s o P) = N*K <= 63
  big acc; memset(&acc, 0, sizeof acc);
  for (int i = N; i >= 0; i--) { big t; mulsmall(&acc, g, &t); acc = t; acc.w[0] ^= (P >> i) & 1; }
  *out = acc;
}
static int deriv_nonzero(uint64_t f) { return (f & 0xAAAAAAAAAAAAAAAAULL) != 0; }
typedef struct __attribute__((packed)) { uint64_t h; uint32_t id; } ent;
static int cmp(const void *a, const void *b) {
  const ent *x = a, *y = b;
  if (x->h != y->h) return x->h < y->h ? -1 : 1;
  return x->id < y->id ? -1 : (x->id > y->id);
}
int main(int argc, char **argv) {
  N = atoi(argv[1]); K = atoi(argv[2]);
  if (N < 1 || N > 28 || K < 1 || N * K > 63 || N * N * K + 64 >= 64 * W) { fprintf(stderr, "out of range\n"); return 2; }
  uint64_t tot = 1ULL << N;
  ent *E = malloc(tot * sizeof(ent));
  uint64_t truePairs = 0, trivial = 0, nontrivSep = 0, nontrivInsep = 0, spurious = 0;
  for (uint64_t slow = 0; slow < (1ULL << K); slow++) {
    uint64_t s = slow | (1ULL << K);
    #pragma omp parallel for schedule(static)
    for (uint64_t low = 0; low < tot; low++) {
      uint64_t P = low | (1ULL << N);
      E[low].h = ev(P, N, ev(s, K, ev(P, N, A0))); E[low].id = (uint32_t)low;
    }
    qsort(E, tot, sizeof(ent), cmp);
    for (uint64_t i = 0; i < tot;) {
      uint64_t j = i; while (j < tot && E[j].h == E[i].h) j++;
      if (j - i > 1) {
        big *C = malloc((j - i) * sizeof(big));
        for (uint64_t a = i; a < j; a++) compose(E[a].id | (1ULL << N), s, &C[a - i]);
        for (uint64_t a = i; a < j; a++) for (uint64_t b = a + 1; b < j; b++) {
          if (memcmp(&C[a - i], &C[b - i], sizeof(big)) != 0) { spurious++; continue; }
          truePairs++;
          if ((E[a].id ^ E[b].id) == 1) { trivial++; continue; }
          int sep = deriv_nonzero(E[a].id | (1ULL << N)) && deriv_nonzero(s);
          if (sep) nontrivSep++; else nontrivInsep++;
          printf("NONTRIVIAL%s N=%d k=%d P_low=%x Q_low=%x s=%llx\n", sep ? "" : " (inseparable)", N, K, E[a].id, E[b].id, (unsigned long long)s);
        }
        free(C);
      }
      i = j;
    }
  }
  printf("N=%d k=%d: %llu polys P x %llu twists s; twisted collision pairs %llu, with P-Q=1: %llu, "
         "P-Q not constant and (P o s)'!=0: %llu, P-Q not constant and (P o s)'=0: %llu, spurious fingerprint pairs %llu\n",
         N, K, (unsigned long long)tot, 1ULL << K, (unsigned long long)truePairs, (unsigned long long)trivial,
         (unsigned long long)nontrivSep, (unsigned long long)nontrivInsep, (unsigned long long)spurious);
  return 0;
}
