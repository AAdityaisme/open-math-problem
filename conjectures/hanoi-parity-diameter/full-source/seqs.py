h=lambda m:2**m-1
b=[0,1];X=[0,1];Y=[0,1]   # Y_1: disc1 at parity =1; X_1: disc 1 to N2 =1
for n in range(2,26):
    k=(n-1)//2;k2=(n-2)//2
    b.append(Y[n-1]+2**k);X.append(b[n-1]+2**k);Y.append(b[n-2]+2**(k+1)+2**k2-1)
if __name__=="__main__":
    print(" n    a    b    X    Y   Y-b  X-b")
    for n in range(1,21):print("%2d %5d %4d %4d %4d %4d %4d"%(n,2*b[n-1]+1,b[n],X[n],Y[n],Y[n]-b[n],X[n]-b[n]))
