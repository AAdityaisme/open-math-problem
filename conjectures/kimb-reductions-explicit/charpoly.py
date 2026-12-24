# For each entry: the state vector whose linear evolution gives a(n); its matrix's characteristic polynomial,
# reversed, compared with the claimed g.f. denominator (up to sign) and the minimal annihilator check.
import sympy as sp
t,x=sp.symbols('t x')
def L(c): return sp.Matrix([[0,c],[1,1]])  # mult by r on (u0,u1)
I2=sp.eye(2); Z=sp.zeros(2)
def blk(*Ms):
    return sp.diag(*Ms)
# two-step families: P(n+2)=A P(n+1)+B P(n), state (P(n+1),P(n)) -> 4x4
def two(A,B): return sp.Matrix(sp.BlockMatrix([[A,B],[I2,Z]]))
E={
 'A192232':two(L(1),I2), 'A192235':two(2*L(1),-I2),
 'A192352':L(1)+1*I2, 'A192353':L(1)+2*I2,'A192354':L(1)+2*I2,'A192355':L(2)+2*I2,
}
# halfsum: (r+k)^n and (r-k)^n separately -> 4x4 block diag
for A,c,k in [('A192352',1,1),('A192353',1,2),('A192354',1,2),('A192355',2,2)]:
    E[A]=blk(L(c)+k*I2,L(c)-k*I2)
# 1 + x^i + x^j : state (1, r^n, r^(2n)) -> 1x1 + 2x2 + 2x2
for A,c in [('A192465',2),('A192468',3),('A192469',3),('A192471',1),('A192472',1),('A192474',1),('A192475',1)]:
    E[A]=blk(sp.Matrix([[1]]),L(c),L(c)**2)
den={'A192232':'x^4+x^3-3*x^2-x+1','A192235':'1-2*x-2*x^2-2*x^3+x^4','A192352':'(x^2-3*x+1)*(x^2-x-1)',
 'A192353':'(x^2+3*x+1)*(5*x^2-5*x+1)','A192354':'(x^2+3*x+1)*(5*x^2-5*x+1)','A192355':'(x-1)*(3*x+1)*(4*x-1)',
 'A192465':'(x-1)*(x+1)*(2*x-1)*(4*x-1)','A192468':'(x-1)*(3*x^2+x-1)*(9*x^2-7*x+1)','A192469':'(3*x^2+x-1)*(9*x^2-7*x+1)',
 'A192471':'(x-1)*(x^2-3*x+1)*(x^2+x-1)','A192472':'(x-1)*(x^2-3*x+1)*(x^2+x-1)','A192474':'(x-1)*(x^2-3*x+1)*(x^2+x-1)',
 'A192475':'(x^2-3*x+1)*(x^2+x-1)'}
for A,Mx in E.items():
    cp=sp.factor(Mx.charpoly(t).as_expr())
    rev=sp.factor(sp.expand(t**Mx.shape[0]*cp.subs(t,1/t)).subs(t,x))
    D=sp.factor(sp.sympify(den[A].replace('^','**')))
    q=sp.cancel(rev/D)
    print(A, 'charpoly', cp, '| reversed', rev, '| claimed den', D, '| ratio', q)
