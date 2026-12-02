// Grow A = {1 = a1 < a2 < ...} one element at a time, a_{k+1} <= X_k + 1 (X_k = largest X with [0,X] in 3L_k).
// An element a is SETTLED at stage k if some n <= a_k is not a sum of at most 4 elements of L_k \ {a}
// (permanent: later elements are larger than n).  Keep at most T unsettled ("pending") elements at every stage.
// DFS; reports the deepest chain found for the given T within a node budget.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define W 96                       /* 6144 bits */
typedef struct { uint64_t w[W]; } B;
static int T, maxdepth, el[400], bestd, best[400], bests, bestsk, bestS[400]; static long long nodes, budget; static int limW;
static inline void orshift(B *dst, const B *src, int s, int nw){
    int q = s >> 6, m = s & 63;
    for (int i = nw - 1; i >= q; i--){
        uint64_t v = src->w[i - q] << m;
        if (m && i - q - 1 >= 0) v |= src->w[i - q - 1] >> (64 - m);
        dst->w[i] |= v;
    }
}
static inline int get(const B *b, int i){ return (b->w[i >> 6] >> (i & 63)) & 1; }
static void hs(B *out, int n, int skip, int h, int nw){
    B cur; memset(&cur, 0, sizeof(uint64_t) * nw); cur.w[0] = 1;
    for (int j = 0; j < h; j++){ B nx; memcpy(&nx, &cur, sizeof(uint64_t) * nw); for (int i = 0; i < n; i++) if (i != skip) orshift(&nx, &cur, el[i], nw); memcpy(&cur, &nx, sizeof(uint64_t) * nw); }
    memcpy(out, &cur, sizeof(uint64_t) * nw);
}
static int settled[400];
static int rec(int k){                                    /* L_k = el[0..k-1] */
    if (nodes++ > budget) return 1;
    int top = el[k - 1]; int nw = (3 * top + 200) / 64 + 1; if (nw > W) return 0;
    int pend = 0, newly[400], nn = 0;
    for (int i = 0; i < k; i++) if (!settled[i]){
        B s4; int nw4 = top / 64 + 2; hs(&s4, k, i, 4, nw4); int ok = 0;
        for (int n = el[i]; n <= top; n++) if (!get(&s4, n)){ ok = 1; break; }
        if (ok){ settled[i] = 1; newly[nn++] = i; } else pend++;
    }
    int res = 0;
    if (pend <= T){
        if (k > bestd){ bestd = k; memcpy(best, el, sizeof(int) * k); }
        if (k - pend > bests){ bests = k - pend; bestsk = k; memcpy(bestS, el, sizeof(int) * k); }
        if (k < maxdepth){
            B s3; hs(&s3, k, -1, 3, nw); int X = 0; while (get(&s3, X + 1)) X++;
            for (int v = X + 1; v > top; v--){ el[k] = v; settled[k] = 0; if (rec(k + 1)){ res = 1; break; } }
        }
    }
    for (int i = 0; i < nn; i++) settled[newly[i]] = 0;
    return res;
}
int main(int argc, char **argv){
    T = atoi(argv[1]); maxdepth = atoi(argv[2]); budget = atoll(argv[3]);
    el[0] = 1; settled[0] = 0; bestd = 0; nodes = 0; rec(1);
    printf("T=%d: deepest chain %d elements (nodes %lld%s): {", T, bestd, nodes, nodes > budget ? ", budget hit" : ", search complete");
    for (int i = 0; i < bestd; i++) printf("%d%s", best[i], i + 1 < bestd ? "," : ""); printf("}\n");
    printf("   most settled elements at any node: %d, in {", bests); for (int i = 0; i < bestsk; i++) printf("%d%s", bestS[i], i + 1 < bestsk ? "," : ""); printf("}\n");
    return 0;
}
