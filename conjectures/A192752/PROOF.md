# Proof of Mathar's conjecture for A192752

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Let q = x² − x − 1. Write the reduction of p(n,x) as u(n)x + v(n), so a(n) = v(n).

**Recursion.** p(0) = 1 gives (u,v)(0) = (0,1). If p(n) ≡ ux + v (mod q), then
p(n+1) = x·p(n) + 4n+7 ≡ ux² + vx + 4n+7 ≡ u(x+1) + vx + 4n+7 = (u+v)x + (u + 4n+7).
So u(n+1) = u(n) + v(n) and v(n+1) = u(n) + 4n + 7. (Explicitly, p(n) = u(n)x + v(n) + q·s(n) with s(n+1) = x·s(n) + u(n), and since deg(ux+v) < 2 this is the remainder.)

**Recurrence.** v(n+3) − 2v(n+2) + v(n) = [u(n+1) + u(n) + 8n + 22] − 2[u(n+1) + 4n + 11] + v(n) = u(n) − u(n+1) + v(n) = 0.

**G.f.** (x−1)(x²+x−1) = 1 − 2x + x³. With A(x) = Σ a(n)xⁿ, the coefficient of xⁿ in (1 − 2x + x³)A is a(0)=1, a(1) − 2a(0) = 5, a(2) − 2a(1) = 12 − 14 = −2, and 0 for n ≥ 3 by the recurrence. So (1 − 2x + x³)A = 1 + 5x − 2x², and the denominator has constant term 1, so it is invertible.

**Fibonacci form.** Both sides satisfy f(n+3) = 2f(n+2) − f(n) (for F(n)−1: the constants cancel since 1 − 2 + 1 = 0, and F(n+3) − 2F(n+2) + F(n) = 0) and agree at n = 0, 1, 2.

**Differences.** d(n) = a(n+2) − a(n+1) has d(0) = 5, d(1) = 11, and d(n+2) = a(n+4) − a(n+3) = a(n+3) − a(n+1) = d(n) + d(n+1) using a(n+4) = 2a(n+3) − a(n+1). ∎
