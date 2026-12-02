// Integer "self-witnessing levels": L = {0 < a1 < ... < ar} in [1, M], X = largest X with [0, X] in 3L (sums of at most 3).
// Requirement: every a in L has some n <= X that is not a sum of at most 4 elements of L \ {a}.
// Reports, for each r, how many such L exist and the ones with the largest X.
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static int r, M; static int el[16]; static long long cnt; static int bestX; static int best[8][16]; static int nbest;
static inline u128 hs(int skip, int h){
    u128 cur = 1;
    for (int j = 0; j < h; j++){ u128 nx = cur; for (int i = 0; i < r; i++) if (i != skip) nx |= cur << el[i]; cur = nx; }
    return cur;
}
static void rec(int k, int start){
    if (k == r){
        u128 s3 = hs(-1, 3); int X = 0; while (X < 126 && ((s3 >> (X + 1)) & 1)) X++;
        if (X < el[r - 1]) return;                         // the level must at least cover up to its own top
        u128 mask = (X >= 127) ? ~(u128)0 : (((u128)1 << (X + 1)) - 1);
        for (int i = 0; i < r; i++) if ((hs(i, 4) & mask) == mask) return;
        cnt++;
        if (X > bestX){ bestX = X; nbest = 0; }
        if (X == bestX && nbest < 8){ for (int i = 0; i < r; i++) best[nbest][i] = el[i]; nbest++; }
        return;
    }
    int saver = r; r = k; u128 s3 = hs(-1, 3); r = saver;      /* prune: the next element is at most (first uncovered number) */
    int X = 0; while (X < 126 && ((s3 >> (X + 1)) & 1)) X++;
    int hi = X + 1; if (hi > M - (r - 1 - k)) hi = M - (r - 1 - k);
    for (int v = start; v <= hi; v++){ el[k] = v; rec(k + 1, v + 1); }
}
int main(int argc, char **argv){
    for (int a = 1; a + 1 < argc; a += 2){
        r = atoi(argv[a]); M = atoi(argv[a + 1]); cnt = 0; bestX = -1; nbest = 0;
        el[0] = 1; rec(1, 2);
        printf("r=%d M=%d: %lld sets with every element needed; largest covered X = %d\n", r, M, cnt, bestX);
        for (int b = 0; b < nbest; b++){ printf("   {"); for (int i = 0; i < r; i++) printf("%d%s", best[b][i], i + 1 < r ? "," : "}\n"); }
        fflush(stdout);
    }
    return 0;
}
