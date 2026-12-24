// plays the zone strategy (as responder, with one optional opponent pass) against EVERY opponent line; asserts exact dead count
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int K,m,a,P,D; vector<int> st; set<pair<u32,int>> seen; long lines=0;
bool legal(u32 q,int c){ if(c<0||c>=a||(q>>c&1))return false; q|=1u<<c; int run=0; for(int i=0;i<a;i++){run=(q>>i&1)?run+1:0; if(run>=K)return false;} return true;}
bool full(u32 q,int j){for(int i=0;i<m;i++)if(!(q>>(st[j]+i)&1))return false;return true;}
void die(const char*s,u32 q){printf("FAIL %s k=%d a=%d q=%x\n",s,K,a,q);exit(1);}
void opp(u32 q,int pass);
void resp(u32 q,int last,int pass){ int j0=-1; for(int j=0;j<(int)st.size();j++) if(!full(q,j)){ if(j0<0)j0=j; if(last>=st[j]-m-1&&last<=st[j]+2*m){j0=j;break;} }
  if(j0>=0){ for(int i=0;i<m;i++){int c=st[j0]+i; if(!(q>>c&1)&&!legal(q,c))die("zone cell dead",q);} // every empty cell of that zone must be legal
    for(int i=0;i<m;i++){int c=st[j0]+i; if(!(q>>c&1)) opp(q|1u<<c,pass);} return; }
  bool any=false; for(int c=0;c<a;c++) if(legal(q,c)){any=true;opp(q|1u<<c,pass);}
  if(!any&&a-__builtin_popcount(q)!=D)die("dead count",q); }
void opp(u32 q,int pass){ if(!seen.insert({q,pass}).second)return; lines++; bool any=false; for(int c=0;c<a;c++) if(legal(q,c)){any=true;resp(q|1u<<c,c,pass);} if(!any&&a-__builtin_popcount(q)!=D)die("dead count",q); if(pass&&any)resp(q,-99,0); }
int main(int c,char**v){K=atoi(v[1]);m=K/2;P=3*m+2;int N=atoi(v[2]);
 for(a=0;a<=N;a++){int q=a/P,r=a%P;st.clear();seen.clear();lines=0; if(r<=2*m){D=2*q;int s=max(r,m)+1;for(int j=0;j<q;j++)st.push_back(s+j*P);}else{D=2*q+1;for(int j=0;j<=q;j++)st.push_back(j*P);}
  opp(0,1);} printf("k=%d ok to a=%d, last positions %ld\n",K,N,lines);}
