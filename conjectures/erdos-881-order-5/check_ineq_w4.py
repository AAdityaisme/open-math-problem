"""Exact-integer check of the w = 4 appendix inequalities of order5-proof.tex at worst-case parameters."""
from fractions import Fraction as F

w, beta, theta, gamma = 4, 10, 11, 38
D_E, M_Q, D, i0 = 32, 16, 64, 100
C1 = 2**i0
A1 = w*(gamma+1); A2 = 2*A1
Lam = 2**gamma
ok = True
def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name); ok &= bool(cond)

for i in (i0, i0+1, i0+7, 3*i0):
    nu = 2**i; K = nu**beta; lo = Lam**i; hi = Lam*lo
    E = lo // D_E; assert E*D_E == lo
    N = K**(w-1); c = F(2*E, 1024) + 1
    sigma = nu//C1 - 1            # worst case C1(sigma+1) <= nu
    o = nu**theta                  # |Old| <= nu^11
    check(f"N1 i={i}", 32*nu*5*w*K**w*(o+w*K+1)**3*(1+sigma) <= E**2)
    check(f"N2 i={i}", 32*N <= E)
    check(f"N3 i={i}", 128*(N*E+N*N*c) <= N*N*E)
    check(f"N4 i={i}", 32*nu*hi <= K**w)
    g = 2*A1*K
    check(f"N5/N6 i={i}", 32*nu*w*K**w*(g+w*K+1)**(w-1)*sigma <= E**2)
    # N7/N8: worst o, kappa with C1(1+o)^6(1+kappa)^4 <= nu; check the two extremes and a balanced point
    x = A2*K
    for (oo, kk) in ((nu//C1, 0), (0, 0), (1, 1)):
        while C1*(1+oo)**(w+2)*(1+kk)**w > nu and oo > 0: oo //= 2
        if C1*(1+oo)**(w+2)*(1+kk)**w > nu: continue
        check(f"N7 i={i} o={oo.bit_length()}b k={kk}", 64*(w-1)*4*(w-1)*kk*(oo+x+(w-1)*kk+1)**3 <= lo)
        check(f"N8 i={i} o={oo.bit_length()}b k={kk}", 64*(w-1)*(oo+1)**(w+2)*(x+1)**(w-1)*((w-1)*kk+1)**w <= lo)
    kk = int(round((nu/C1)**(1/4)))-1
    while C1*(1+kk)**w > nu: kk -= 1
    check(f"N7 i={i} kappa max", 64*(w-1)*4*(w-1)*kk*(0+x+(w-1)*kk+1)**3 <= lo)
    check(f"N8 i={i} kappa max", 64*(w-1)*(0+1)**(w+2)*(x+1)**(w-1)*((w-1)*kk+1)**w <= lo)
    # P_1: 256(w-1)|Kc| <= L with |Kc| <= nu
    check(f"P1 i={i}", 256*(w-1)*nu <= lo)
    # Prop lev sizes
    check(f"lev Old i={i}", F(nu**11, 2) + A1*nu**10 <= nu**11)
    check(f"lev phases i={i}", hi < nu**(gamma+1))
    # planting interval length
    check(f"plant J length i={i}", F(lo, 4*(w-1)) >= 8)
# St1 at j = i0
j = i0
check("St1(i)", F(2048**j, 2) + A1*1024**j <= 2048**j)
check("St1(ii)", 4*A1 <= 1023*2**j)
check("St1 helper 4A2<=2^(j-1)", 4*A2 <= 2**(j-1))
check("(b)", M_Q*(D+1) <= Lam)
check("(c)", 4*1024 <= 3*Lam)
check("D-1/4 over w-1 > 2", F(4*D-1, 4*(w-1)) > 2)
check("g=2 lower", F(2*D, 3) - F(1, 2) > 3)
check("g=2 upper", F(2*D, 3) + F(3, 4) < D)
check("g=3 lower", F(D, 3) - F(1, 2) > F(3, 2))
check("g=3 upper", F(D, 3) + F(3, 4) < D)
check("P3 two groups exceed n", 2*(F(D)-F(1, 2)) >= D+1)
print("ALL PASS" if ok else "SOME FAIL")
