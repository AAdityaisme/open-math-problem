// Checks A367039 (from its definition) against A085262 (generated from the A085246 recursion), for N terms.
// Usage: ./probe N [b367039.txt]
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef long long ll;
int main(int argc, char** argv) {
  ll N = atoll(argv[1]);
  std::vector<ll> a(N + 1);
  std::vector<char> hit(2 * N + 2);
  a[1] = 0; a[2] = 1;
  for (ll n = 1; n <= N; n++) {
    if (n > 2) {
      ll j = n - 1;
      while (j >= 1 && hit[j]) j--;
      if (j < 1) return printf("undefined at %lld\n", n), 1;
      a[n] = j;
    }
    hit[n + a[n]] = 1; hit[n - a[n]] = 1;
  }
  if (argc > 2) {
    FILE* f = fopen(argv[2], "r"); char line[256]; ll i, v, c = 0;
    while (f && fgets(line, 256, f)) if (sscanf(line, "%lld %lld", &i, &v) == 2 && i <= N) { c++; if (a[i] != v) return printf("b-file mismatch %lld\n", i), 1; }
    printf("b-file terms matched: %lld\n", c);
  }
  std::vector<ll> c(2 * N + 9), B(N + 3);
  B[1] = 1; B[2] = 2; c[1] = 1;
  ll K = 2;
  for (ll n = 1; B[K] <= N; n++) {
    if (B[n + 1] <= 2 * N) c[B[n + 1]] = c[n] + 1;
    B[n + 2] = B[n + 1] + c[n] + 1; K = n + 2;
  }
  ll k = 0;
  for (ll n = 2; n <= N; n++) {
    if (a[n] < a[n - 1]) return printf("decrease at %lld\n", n), 1;
    if (a[n] != a[n - 1] && a[n] != B[++k]) return printf("claim fails at n=%lld\n", n), 1;
  }
  for (ll n = 1; n < N; n++) if ((c[n] != 0) != (a[n + 1] == n)) return printf("nonzero-term check fails at %lld\n", n), 1;
  printf("ok: %lld terms, %lld distinct nonzero values, all equal to A085262 in order\n", N, k);
  printf("A085262:"); for (int i = 1; i <= 67; i++) printf(" %lld", B[i]);
  printf("\nA085246:"); for (int i = 1; i <= 40; i++) printf(" %lld", c[i]); puts("");
}
