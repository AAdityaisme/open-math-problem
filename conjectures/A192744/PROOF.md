# Proof of Mathar's recurrences for A192744

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Reduce p(n,x) mod x² − x − 1 to u(n)x + v(n); a(n) = v(n), (u,v)(0) = (0,1). Since
x·p(n) + (n+1)! ≡ u x² + v x + (n+1)! ≡ (u+v)x + u + (n+1)!,
u(n+1) = u(n) + a(n) and a(n+1) = u(n) + (n+1)!.

**Key identity.** a(n+2) = u(n+1) + (n+2)! = u(n) + a(n) + (n+2)! = a(n+1) − (n+1)! + a(n) + (n+2)!, so

b(n) := a(n+2) − a(n+1) − a(n) = (n+2)! − (n+1)! = (n+1)·(n+1)!.

**2015 recurrence.** (n+1)·b(n+1) = (n+1)(n+2)·(n+2)! = (n+2)²·(n+1)(n+1)! = (n+2)²·b(n). With m = n+3 this reads (m−2)b(m−2) − (m−1)² b(m−3) = 0; expanding b gives (m−2)a(m) − (m² − m − 1)a(m−1) + (m² − 3m + 3)a(m−2) + (m−1)²a(m−3) = 0, which is Mathar's line times −1.

**2014 recurrence.** Matching coefficients, Mathar's left side at index m equals b(m−2) − (m+1)b(m−3) + (m−2)b(m−4). With k = (m−3)!, this is (m−2)k[(m−1)² − (m+1)(m−2) + (m−3)] = (m−2)k·0 = 0. ∎
