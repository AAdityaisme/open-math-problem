M=60
reg=lambda d,C,p,q: (q<=p and 2*p-q<=C) if d==0 else (q<=p<C and 2*p-q<=C) if d==-1 else (q<p and 2*p-q<=C+1)
T={}
for d in(0,-1,1):
  for cp in range(M):
    for r in range(3):
      C=(3*cp+r)//2
      for p in range(C+3):
        for q in range(p+1):
          if not reg(d,C,p,q) or (d==0 and p==C): continue
          ok=set()
          for f in(0,1):
            for g in(0,1):
              p1,j=divmod(2*p+f,3);q1,l=divmod(2*q+g,3);s=r+d-2*j+l
              if s%3 or s//3 not in(-1,0,1) or not reg(s//3,cp,p1,q1): continue
              e=s//3
              me=(e==-1 and p1==q1) or (e==0 and p1==cp)
              strict = d>=0 or q<p
              if me and (l>j or (strict and l>=j)): continue
              ok.add((e,f,g))
          K=(d,r,p%3,q%3,q==p)
          T[K]=T.get(K,ok)&ok
assert all(T.values())
H={0:'H0',-1:'H1',1:'H2'}
def case(d,r,a,b,eq,ind):
    k=(d,r,a,b,eq)
    if k not in T: return ind+'· omega\n'
    e,f,g=min(T[k]); return ind+f'· tryKey {H[e]} p q {f} {g}\n'
def block(d,r,eq,ind='  '):
    s=''
    for a in range(3):
        for b in range(3): s+=case(d,r,a,b,eq,ind)
    return s
concl={0:('q ≤ p → p < c (3 * k + %d) → 2 * p ≤ c (3 * k + %d) + q','2 * m = t + (3 * k + %d)','t < m'),
-1:('q ≤ p → p < c (3 * k + %d) → 2 * p ≤ c (3 * k + %d) + q','2 * m + 1 = t + (3 * k + %d)','(t < m ∨ p ≤ q)'),
1:('q < p → 2 * p ≤ c (3 * k + %d) + q + 1','2 * m = t + (3 * k + %d) + 1','t < m')}
nm={0:'z',-1:'m',1:'p'}
out=''
for d in(0,-1,1):
  for r in range(3):
    h,e,t=concl[d]; h=h.replace('%d',str(r)); e=e.replace('%d',str(r))
    out+=f'''theorem step_{nm[d]}{r} (k : ℕ) (H0 : KeyZ k) (H1 : KeyM k) (H2 : KeyP k) (p q : ℕ) :
    {h} →
    ∃ m t, {e} ∧ c m = p ∧ c t = q ∧ t ≤ m ∧ {t} := by
  have E := c_rec k {r} (by omega)
  '''
    n=h.count('→')+1
    out+='intro '+' '.join(f'h{i}' for i in range(1,n+1))+'\n'
    if d==1:
        out+='  mod3 p q\n'+block(d,r,False)
    else:
        out+='  rcases Nat.lt_or_ge q p with hqp | hqp\n  · mod3 p q\n'+block(d,r,False,'    ')+'  · mod3 p q\n'+block(d,r,True,'    ')
    out+='\n'
print(out)
