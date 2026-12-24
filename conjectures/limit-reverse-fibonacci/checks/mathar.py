from exact import run,F
G=[0,1]
while len(G)<60:G.append(G[-1]+G[-2])
ms,_,_=run(2,3,12000)
print([(q,ms[G[q]-5]+5==G[2*q-4]) for q in range(5,21) if G[q]-5<len(ms)])
ms,_,_=run(0,0,12000)
print([(q,ms[G[q]]) for q in range(2,20)])
