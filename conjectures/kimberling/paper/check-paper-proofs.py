"""Check every witness and membership claim in the case analyses of Sections 4 and 5
of kimberling-gaps.tex, for all x <= N. Run: python3 check-paper-proofs.py (about 10 s,
no packages). Expected output: "fails: 0", "witness exceptions: [('A325440', 2, 1)]"
(x = 2 for A325531, treated separately in the text), "fails after extra: 0"."""
def build(f,g,N):
    ex=bytearray(N+1); S=bytearray(N+1)
    for x in range(1,N+1):
        if not ex[x]:
            S[x]=1
            for v in (f(x),g(x)):
                if 0<v<=N: ex[v]=1
    return S
MAPS={
 'A325417':(lambda y:2*y,lambda y:3*y+1),
 'A325419':(lambda y:3*y,lambda y:2*y+1),
 'A077477':(lambda y:2*y+1,lambda y:3*y+1),
 'A325425':(lambda y:2*y,lambda y:3*y//2),
 'A325427':(lambda y:2*y+1,lambda y:3*y//2),
 'A325429':(lambda y:3*y,lambda y:3*y//2),
 'A325462':(lambda y:2*y,lambda y:3*y-1),
 'A325464':(lambda y:2*y,lambda y:3*y-2),
 'A325440':(lambda y:2*y-1,lambda y:3*y-1),
 'A325442':(lambda y:2*y-1,lambda y:3*y),
 'A325539':(lambda y:2*y+1,lambda y:3*y+2),
}

N=1_000_000
def v(p,n):
    k=0
    while n%p==0: n//=p;k+=1
    return k
fails=[]
def chk(name,cond,msg):
    if not cond: fails.append((name,msg))
S={k:build(*MAPS[k],N+80) for k in MAPS}
def C(s,x): return not S[s][x]
def M(s,x): return bool(S[s][x])
# --- valuation lemmas
for x in range(6,N,6):
    chk('L445',M('A325417',x)==(v(2,x)%2==0),x)
    chk('L527',M('A325462',x)==(v(2,x)%2==0),x)
    chk('L529a',M('A325464',x)==(v(2,x)%2==0),x)
for x in range(5,N,6): chk('L497',M('A077477',x)==(v(2,x+1)%2==0),x)
for x in range(7,N,6):
    chk('L529b',M('A325464',x)==(v(3,x-1)%2==0),x)
    chk('L531',M('A325440',x)==(v(2,x-1)%2==0),x)
# --- forced classes
def forced(s,members,nonmembers,mod):
    for x in range(1,N):
        if x%mod in members: chk(s+'free',M(s,x),x)
        if x%mod in nonmembers and x>=mod: chk(s+'forcedC',C(s,x),x)
forced('A325417',{3,5},{6,10},12); forced('A325417',set(),{10,16},18)
forced('A325462',{1,3},{2,6},12); forced('A325462',set(),{2,8},18)
forced('A077477',{0,2},{1,5},12); forced('A077477',set(),{1,7},18)
forced('A325464',{3,5},{6,10},12); forced('A325464',set(),{7,13},18)
forced('A325440',{0,4},{7,11},12); forced('A325440',set(),{11,17},18)
# --- case analyses: for x in C, x>=60, claimed witness
def first_gap(s,x):
    e=1
    while M(s,x+e): e+=1
    return e
def case(s,x,T):
    d=first_gap(s,x); return d in T
for s,T in [('A325417',{1,2,3,4,6}),('A325462',{1,2,3,4,6}),('A077477',{1,2,3,4,6}),('A325464',{1,2,3,4,5}),('A325440',{1,2,3,4,6})]:
    for x in range(1,N):
        if C(s,x): chk(s+'gap',case(s,x,T),x)
# A325445 specific steps
for x in range(13,N,12):  # x=12m+1
    m=(x-1)//12
    if C('A325417',x):
        chk('445r1a',M('A325417',4*m),x); chk('445r1b',C('A325417',2*m),x)
        chk('445r1c',M('A325417',6*m+1),x); chk('445r1d',C('A325417',12*m+2),x)
for k in range(0,N//36-2):
    x=36*k+34
    if v(2,k+1)%2==1: chk('445r34a',C('A325417',x+2),x)
    else: chk('445r34b',M('A325417',18*k+19) and C('A325417',x+4),x)
# A325527 r=6 mod 12
for x in range(18,N,12):
    m=(x-6)//12
    if m%3 in (0,1): chk('527a',M('A325462',4*m+3) and C('A325462',x+2),x)
for k in range(0,N//36-2):
    x=36*k+30
    if v(2,k+1)%2==0: chk('527b',M('A325462',18*k+17) and C('A325462',x+4),x)
    else: chk('527c',C('A325462',x+6) and M('A325462',x+5),x)
# A325497 r=5 mod 12
for x in range(17,N,12):
    m=(x-5)//12
    if m%3 in (0,1): chk('497a',M('A077477',4*m+2) and C('A077477',x+2),x)
for k in range(0,N//36-2):
    x=36*k+29
    chk('497always',C('A077477',x),x)
    if v(2,k+1)%2==0: chk('497b',M('A077477',18*k+16) and C('A077477',x+4),x)
    else: chk('497c',C('A077477',x+6) and M('A077477',x+5),x)
# A325529 r=0 and r=10
for m in range(1,N//12-2):
    x=12*m
    if v(3,m)%2==0: chk('529r0a',C('A325464',x+1),x)
    else: chk('529r0b',M('A325464',6*m+1) and C('A325464',x+2),x)
for k in range(0,N//36-2):
    x=36*k+34
    if v(3,k+1)%2==0: chk('529r34a',M('A325464',18*k+19) and C('A325464',x+4),x)
    else: chk('529r34b',C('A325464',x+3),x)
for x in range(60,N):
    if x%36 in (10,22): chk('529r10/22',C('A325464',x+3),x)
# A325531 r=2 and r=11
for x in range(14,N,12):
    m=(x-2)//12
    if C('A325440',x):
        chk('531r2a',M('A325440',4*m+1),x); chk('531r2b',C('A325440',2*m+1),x)
        chk('531r2c',M('A325440',6*m+2),x); chk('531r2d',C('A325440',x+1),x)
for k in range(0,N//36-2):
    x=36*k+35
    if v(2,k+1)%2==0: chk('531r35a',M('A325440',18*k+20) and C('A325440',x+4),x)
    else: chk('531r35b',C('A325440',x+2),x)
print('fails:',len(fails),fails[:10])
# all-x witness tables (paper Section 5), specials via the step checks above
W={'A325417':{0:6,1:1,2:4,4:2,6:4,7:3,8:2},'A325462':{0:2,2:4,4:2,5:1,8:6,10:4,11:3},
   'A077477':{1:4,3:2,4:1,7:6,9:4,10:3,11:2},'A325464':{1:5,2:4,4:2,6:4,7:3,8:2},
   'A325440':{1:6,2:1,3:4,5:2,7:4,8:3,9:2}}
W36={'A325417':{10:6,22:6},'A325531':{},'A325440':{11:6,23:6},'A325464':{10:3,22:3}}
bad=[]
for s in W:
    for x in range(1,N):
        if S[s][x]: continue
        e=W[s].get(x%12) or W36.get(s,{}).get(x%36)
        if e is None: continue
        if S[s][x+e] or (e==6 and not S[s][x+5]): bad.append((s,x,e))
print('witness exceptions:',bad)
# A325523 mod 9 and A325542 mod 36 forced classes, all x
for x in range(1,N):
    if x%9 in (3,6,7): chk('523',C('A325429',x),x)
    if x%3==2: chk('523free',M('A325429',x),x)
    if x%36 in (1,2,9,13,14,20,21,25,32,33) and x>2: chk('542',C('A325539',x),x)
print('fails after extra:',len(fails),fails[:5])
