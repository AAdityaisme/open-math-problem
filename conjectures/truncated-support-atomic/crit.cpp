// Test: aw(TS_t(n;a,b)) = -floor((n-R)/a) - d, d = [a==1 && (b-1-t)|(b-1)], by outcome search on G(n)+k*up(or down)+*N.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
int a,b,t; unordered_map<u,bool> M;
// position: heap n, k (ups if >0, downs if <0), nimber h (stars from up-moves xor in)
bool win(int n,int k,int h,int left){ u key=((u)n<<32)|((u)(k+512)<<16)|(h<<1)|left; auto it=M.find(key); if(it!=M.end())return it->second; bool r=false; int o=!left;
 if(left){for(int i=1;i<=min(a,n)&&!r;i++) r=!win(n-i,k,h,o); if(!r&&k>0) r=!win(n,k-1,h,o); if(!r&&k<0) r=!win(n,k+1,h^1,o);}
 else {for(int i=t+1;i<=min(b,n)&&!r;i++) r=!win(n-i,k,h,o); if(!r&&k>0) r=!win(n,k-1,h^1,o); if(!r&&k<0) r=!win(n,k+1,h,o);}
 for(int j=0;j<h&&!r;j++) r=!win(n,k,j,o);
 return M[key]=r;}
int fl(int x,int y){return x/y;}
int main(int c,char**v){int A0=atoi(v[1]),A1=atoi(v[2]),D=atoi(v[3]); long tot=0,bad=0,exc=0,a1ok=0; auto T0=time(0);
 for(a=A0;a<=A1;a++)for(int d=2;d<=D;d++)for(t=1;t<d;t++){ if(time(0)-T0>45){printf("time stop a=%d d=%d\n",a,d);goto end;} b=a+d;M.clear();int R=(d/(d-t))*(a+t+1);int e=(a==1&&d%(d-t)==0);
  for(int n=R;n<=R+4*a+1;n++)for(int N:{2,7,16}){int w=fl(n-R,a)+e; bool ok=win(n,w+1,N,1)&&!win(n,w+1,N,0)&&win(n,w-1,N,0)&&!win(n,w-1,N,1);tot++;if(!ok){bad++;if(bad<10)printf("BAD a%d b%d t%d n%d N%d\n",a,b,t,n,N);} if(ok&&e)exc++; if(ok&&a==1&&!e&&2*t>=d)a1ok++;}}
 end: printf("a%d..%d d<=%d checks %ld bad %ld; a=1 exceptional %ld; a=1 in conj range where formula HOLDS %ld\n",A0,A1,D,tot,bad,exc,a1ok);}
