// Checks A361172 (from its definition) against the b-file, the row formula, and A060432, for N terms.
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef long long ll;
int main(int c, char** v) {
  ll N = atoll(v[1]);
  std::vector<ll> a(N + 2), last(N + 2, 0);
  ll r = 1, j = 1, S = 0, firsts = 0, x = 1;
  auto T = [](ll j) { return j * (j - 1) / 2; };
  for (ll n = 1; n <= N; n++) {
    a[n] = x;
    if (x != T(j) + 1 + (r - T(j) - 1) % j) return printf("row formula fails at %lld\n", n), 1;
    if (T(j + 1) < r) j++; else r++, j = 1;
    ll p = last[x]; last[x] = n;
    if (!p) {
      firsts++; S += (ll)floor(sqrt(2.0 * firsts) + 0.5);
      if (S != n || x != firsts) return printf("claim fails at %lld\n", n), 1;
      x = 1;
    } else for (x = 1; last[x] >= p; x++);  // v is in a[p..n] iff its latest occurrence is >= p
  }
  FILE* f = fopen(v[2], "r"); ll i, y, b = 0;
  while (fscanf(f, "%lld %lld", &i, &y) == 2) { if (a[i] != y) return printf("b-file differs at %lld\n", i), 1; b++; }
  printf("ok: %lld terms, %lld first occurrences, %lld b-file terms\n", N, firsts, b);
}
