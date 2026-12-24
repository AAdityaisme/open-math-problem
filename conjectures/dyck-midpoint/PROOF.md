# Proof: two Dyck-path midpoint conjectures (A112412, A132889)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

U and D are up and down steps. A path of semilength n has 2n steps; step i (from 0) goes from x = i to x = i+1.

## 1. A112412

**Theorem 1.** For every n and every integer d, the number of Dyck n-paths with
(ascents of length 1) − (descents of length 1) = d equals the number with
(peaks at x < n) − (peaks at x > n) = d. Scambler's comment is d = 0.

Take στ = 1 and put s = 2 − σ − τ. It is enough to show that both weighted counts (σ marks the first statistic,
τ the second) have the same generating function. Both satisfy

    (1 − s z²) G = 1 + (z − s z² + s z³) G².                                             (Q)

**Short runs.** Let w(p) = σ^(short ascents) τ^(short descents) and G = Σ w(p) z^semilength. A nonempty path is
p = U q D r. Runs do not cross the return to height 0, so w(p) = w(UqD) w(r). For q nonempty, wrapping q in U…D
lengthens its first ascent and last descent. It removes one short ascent exactly when q starts with UD, and one short
descent exactly when q ends with UD. For q empty, w(UD) = στ = 1. With A, B, K the generating functions of paths
that start with UD, end with UD, and do both, and W = Σ w(UqD) z^|q|:

    G = 1 + zWG,   A = zG,   B = zG,   K = zB + z,   W = G + (τ−1)A + (σ−1)B + sK.

(1/σ − 1 = τ − 1, and 1/(στ) − 1/σ − 1/τ + 1 = s.) Eliminating A, B, K, W gives (Q).

**Peaks around the midpoint.** Let T(L,k) be the function of a height h that sums, over nonnegative paths of L steps
from h down to 0, the weight σ per peak at x < k, 1 per peak at x = k, τ per peak at x > k (x measured from the start
of the piece). We want T(2n, n) at h = 0. Let (Hf)(h) = f(h+1) + f(h−1), with f(−1) = 0. Splitting off the first
step, and correcting when the piece starts with a peak,

    T(L+2, k) = H T(L+1, k−1) + (θ−1) T(L, k−2),   θ = σ, 1, τ for k > 1, k = 1, k = 0.

Put a = 1−σ, b = 1−τ, and let f_0 = 1, f_1 = x, f_{m+2} = x f_{m+1} − a f_m; g_m is the same with b. Induction
gives T(k+m, k) = f_k(H) g_m(H) e₀, where e₀ is the indicator of height 0. So the midpoint count is
f_n(H) g_n(H) e₀ at height 0.

The products P_n = f_n g_n satisfy

    P_{n+4} = x²P_{n+3} − (a+b)x²P_{n+2} + 2ab P_{n+2} + ab x²P_{n+1} − a²b²P_n.

Since στ = 1, a + b = ab = s. With F(h) = Σ_n zⁿ (P_n(H)e₀)(h), the recurrence and its first cases give

    (1 − s z²)² F = (z − s z² + s z³) H²F + (1 − s z²) e₀.                                (L)

(L) has only one power-series solution: a difference of two solutions is divisible by every power of z. Let G solve
(Q), r = (1 − s z²)G − 1 = (z − s z² + s z³)G², F(2j) = G r^j and F(odd) = 0. For j ≥ 1,
(H²F)(2j) = G r^(j−1)(1+r)², and (1+r)² = (1 − s z²)²G², so the right side of (L) is
(1 − s z²)² G r^(j−1) · r. For j = 0, (H²F)(0) = G(1+r), and (L) is (Q) times 1 − s z². So F(0) = G. ∎

## 2. A132889

**Theorem 2.** The sum of LIS(π) over 321-avoiding π in S_n equals the number of ascents of length 1 at or right of
x = n+1, summed over Dyck (n+1)-paths.

**Right side.** Such an ascent is a U preceded and followed by D, that is a factor DUD whose first D is step j with
n ≤ j < 2n. (The last step of a path is D, so a short ascent there is always followed by D.) Deleting the UD that
follows this D is a bijection onto Dyck n-paths with a marked D at step j. So the right side counts down steps in the
second halves of Dyck n-paths. If the midpoint height is h, that half has (n+h)/2 down steps. With B(n,h) the number
of nonnegative paths of n steps from 0 to h,

    right side = Σ_h B(n,h)² (n+h)/2.

**Left side.** By Robinson–Schensted, 321-avoiding permutations of [n] correspond to pairs of standard tableaux of one
shape with at most two rows, and LIS is the length of the first row. For shape ((n+h)/2, (n−h)/2) there are B(n,h)
tableaux and the first row has length (n+h)/2. The sum is the same. This count is Theorem 4 of
Deutsch–Hildebrand–Wilf. ∎

Mathlib has no Robinson–Schensted, so the Lean file proves the two-row case directly: insertion into two rows, LIS as
the size of the first row, 321-avoidance as "no letter lands under a second-row entry", and B(n,h) words per tableau.
