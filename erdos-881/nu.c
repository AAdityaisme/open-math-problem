// For sets L = {1 = a1 < ... < ar} with [0, X] in 3L (X maximal, X >= ar): nu(L) = number of a in L that are needed
// for some n <= X (n is not a sum of at most 4 elements of L \ {a}).  Reports the maximum of nu over all L with r elements.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define W 4
typedef struct { uint64_t w[W]; } B;
static int r, el[20], bestnu, bestX, best[20]; static long long total, hist[20];
static inline void orshift(B *dst, const B *src, int s){
    int q = s >> 6, m = s & 63;
    for (int i = W - 1; i >= q; i--){
        uint64_t v = src->w[i - q] << m;
        if (m && i - q - 1 >= 0) v |= src->w[i - q - 1] >> (64 - m);
        dst->w[i] |= v;
    }
}
static void hs(B *out, int n, int skip, int h){
    B cur; memset(&cur, 0, sizeof cur); cur.w[0] = 1;
    for (int j = 0; j < h; j++){ B nx = cur; for (int i = 0; i < n; i++) if (i != skip) orshift(&nx, &cur, el[i]); cur = nx; }
    *out = cur;
}
static inline int get(const B *b, int i){ return (b->w[i >> 6] >> (i & 63)) & 1; }
static int cover(const B *b){ int X = 0; while (X < 64 * W - 2 && get(b, X + 1)) X++; return X; }
static void rec(int k, int start){
    B s3; hs(&s3, k, -1, 3); int X = cover(&s3);
    if (k == r){
        if (X < el[r - 1]) return;
        total++; int nu = 0;
        for (int i = 0; i < r; i++){ B s4; hs(&s4, r, i, 4); int ok = 0; for (int n = el[i]; n <= X; n++) if (!get(&s4, n)){ ok = 1; break; } nu += ok; }
        hist[nu]++;
        if (nu > bestnu || (nu == bestnu && X > bestX)){ bestnu = nu; bestX = X; memcpy(best, el, sizeof el); }
        return;
    }
    for (int v = start; v <= X + 1; v++){ el[k] = v; rec(k + 1, v + 1); }
}
int main(int argc, char **argv){
    for (int a = 1; a < argc; a++){
        r = atoi(argv[a]); total = 0; bestnu = -1; bestX = -1; memset(hist, 0, sizeof hist);
        el[0] = 1; rec(1, 2);
        printf("r=%d: %lld covering sets; max number of needed elements = %d, e.g. {", r, total, bestnu);
        for (int i = 0; i < r; i++) printf("%d%s", best[i], i + 1 < r ? "," : "}");
        printf(" X=%d; histogram of nu:", bestX); for (int i = 0; i <= r; i++) printf(" %lld", hist[i]); printf("\n"); fflush(stdout);
    }
    return 0;
}
