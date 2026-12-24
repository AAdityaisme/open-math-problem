# exact integer bracket of c for A245920: c in [max a_j, min a_j + 1), a_j = P_j - j*phi. Uses exact.run (400-digit phi).
import sys
from exact import *
cap=int(sys.argv[1]); ms,_,_=run(0,0,cap); M=ms[-1]
A=lambda n:(n*PHI)//SC
P=L=0;H=SC;done=False;jl=jh=0
for j in range(cap+1):
    v=P*SC-j*PHI
    if v>L:L=v;jl=j
    if v+SC<H:H=v+SC;jh=j
    if not done and L*100000>42145*SC and H*100000<42155*SC: print('c in (0.42145,0.42155) certified by the first',j,'terms, m',ms[j]);done=True
    P+=A(M-j+2)-A(M-j+1)
print('N',cap,'c in [',L*10**12//SC,',',H*10**12//SC,') e-12 at j',jl,jh)
