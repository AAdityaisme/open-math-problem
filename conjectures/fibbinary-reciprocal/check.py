"""Independent checks for A300630: listed data, the digit position used in the proof, the claim for all k < 2^22."""
data=[1,2,3,4,6,7,8,12,14,15,16,24,28,30,31,32,48,51,56,60,62,63,64,96,102,112,120,124,126,127,128,192,195,204,224,240,248,252,254,255,256,384,390,399,408,448,451,455,480,496,504,508,510,511,512,768,771,775]
def member(k):
    seen=set(); r=1%k
    if k==1: return True
    while r not in seen:
        if 4*r//k==3: return False
        seen.add(r); r=2*r%k
    return True
got=[k for k in range(1,776) if member(k)]
assert got==data, "data mismatch"
n=0
for k in range(1,1<<22):
    if k&(k>>1): continue
    m=k.bit_length()-1
    if k==1<<m: continue
    n+=1
    assert (2**(m+1)//k)%2==1 and (2**(m+2)//k)%2==1, k
print("data ok", len(data), "terms; non-power Fibbinary k < 2^22 checked:", n)
