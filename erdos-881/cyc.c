// Finite cyclic analogue.  For prime p <= 127 and r nonzero elements: sets A = {0, 1 = a1 < ... < ar} in Z_p with 3A = Z_p
// (sums of at most 3 elements) such that EVERY nonzero a has 4(A\{a}) != Z_p.  Counts them and prints a few.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
static int p, r; static unsigned __int128 FULL; static long long nbasis, nall; static int el[16]; static int shown;
static inline unsigned __int128 rot(unsigned __int128 x, int s){ return ((x << s) | (x >> (p - s))) & FULL; }
static inline unsigned __int128 hsum(const int *e, int n, int skip, int h){
    unsigned __int128 base = 1; for (int i = 0; i < n; i++) if (i != skip) base |= (unsigned __int128)1 << e[i];
    unsigned __int128 cur = base;
    for (int j = 1; j < h; j++){ unsigned __int128 nx = cur; for (int i = 0; i < n; i++) if (i != skip) nx |= rot(cur, e[i]); cur = nx; }
    return cur;
}
static void rec(int k, int start){
    if (k == r){
        if (hsum(el, r, -1, 3) != FULL) return;
        nbasis++;
        for (int i = 0; i < r; i++) if (hsum(el, r, i, 4) == FULL) return;
        nall++;
        if (shown < 4){ shown++; printf("   p=%d A={0", p); for (int i = 0; i < r; i++) printf(",%d", el[i]); printf("}\n"); }
        return;
    }
    for (int v = start; v <= p - (r - k); v++){ el[k] = v; rec(k + 1, v + 1); }
}
int main(int argc, char **argv){
    r = atoi(argv[1]);
    for (int a = 2; a < argc; a++){
        p = atoi(argv[a]); FULL = (((unsigned __int128)1 << p) - 1); nbasis = nall = 0; shown = 0;
        el[0] = 1; rec(1, 2);
        printf("p=%d r=%d: bases of order 3 (containing 1): %lld, with every element needed at order 4: %lld\n", p, r, nbasis, nall);
        fflush(stdout);
    }
    return 0;
}
