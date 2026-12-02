// Symmetric cyclic analogue.  A' = {+-x_1, ..., +-x_s} in Z_N (x_1 = 1, N prime), exact sums.
// Count sets with 3A' = Z_N, and among them those in which every element a has 4(A'\{a}) != Z_N.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define W 6
typedef struct { uint64_t w[W]; } B;
static int N, s; static B FULL; static int x[16]; static long long ncov, nall; static int shown;
static inline B rotl(const B *a, int k){            // rotate left by k in Z_N
    B lo, hi, r; int ws = k / 64, bs = k % 64;
    for (int i = 0; i < W; i++){ lo.w[i] = 0; hi.w[i] = 0; }
    for (int i = W - 1; i >= 0; i--){ if (i - ws < 0) continue; uint64_t v = a->w[i - ws] << bs; if (bs && i - ws - 1 >= 0) v |= a->w[i - ws - 1] >> (64 - bs); lo.w[i] = v; }
    int k2 = N - k; ws = k2 / 64; bs = k2 % 64;
    for (int i = 0; i < W; i++){ if (i + ws >= W) continue; uint64_t v = a->w[i + ws] >> bs; if (bs && i + ws + 1 < W) v |= a->w[i + ws + 1] << (64 - bs); hi.w[i] = v; }
    for (int i = 0; i < W; i++) r.w[i] = (lo.w[i] | hi.w[i]) & FULL.w[i];
    return r;
}
static inline int isfull(const B *a){ for (int i = 0; i < W; i++) if (a->w[i] != FULL.w[i]) return 0; return 1; }
static B sumstep(const B *S, const int *e, int n, int skip){
    B r; memset(&r, 0, sizeof r);
    for (int i = 0; i < n; i++){ if (i == skip) continue; B t = rotl(S, e[i]); for (int j = 0; j < W; j++) r.w[j] |= t.w[j]; }
    return r;
}
static void test(void){
    int e[32], n = 0;
    for (int i = 0; i < s; i++){ e[n++] = x[i]; e[n++] = N - x[i]; }
    B one; memset(&one, 0, sizeof one); one.w[0] = 1;
    B s1 = sumstep(&one, e, n, -1), s2 = sumstep(&s1, e, n, -1), s3 = sumstep(&s2, e, n, -1);
    if (!isfull(&s3)) return;
    ncov++;
    for (int k = 0; k < n; k += 2){                   // by symmetry test one of each pair
        B t1 = sumstep(&one, e, n, k), t2 = sumstep(&t1, e, n, k), t3 = sumstep(&t2, e, n, k), t4 = sumstep(&t3, e, n, k);
        if (isfull(&t4)) return;
    }
    nall++;
    if (shown < 3){ shown++; printf("   N=%d A'={+-", N); for (int i = 0; i < s; i++) printf("%d%s", x[i], i + 1 < s ? ",+-" : "}\n"); }
}
static void rec(int k, int lo){
    if (k == s){ test(); return; }
    for (int v = lo; v <= (N - 1) / 2; v++){ x[k] = v; rec(k + 1, v + 1); }
}
int main(int argc, char **argv){
    s = atoi(argv[1]);
    for (int a = 2; a < argc; a++){
        N = atoi(argv[a]); memset(&FULL, 0, sizeof FULL);
        for (int i = 0; i < N; i++) FULL.w[i / 64] |= 1ULL << (i % 64);
        ncov = nall = 0; shown = 0; x[0] = 1; rec(1, 2);
        printf("N=%d s=%d: symmetric covering sets %lld, with every element needed %lld\n", N, s, ncov, nall); fflush(stdout);
    }
}
