// dense exact SG table: t[(1<<n)|m] for every legal board (n,m); 255 = illegal (run>=K)
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32; typedef unsigned long long u64;
int main(int c,char**v){int K=atoi(v[1]),N=atoi(v[2]);vector<unsigned char>t(2ULL<<N,255);t[1]=0;
 for(int n=1;n<=N;n++){u32 full=(1u<<n)-1,B=1u<<n;
  for(u32 m=full;;m--){
   // runs>=K?
   u64 x=m;{u64 y=m;int have=1;while(have<K){int s=min(have,K-have);y&=y>>s;have+=s;}if(y){if(!m)break;continue;}}
   // dead cells
   u64 dead=0;{ // L[i]: number of consecutive X to the left >=j ; use prefix ands
     u64 l[16],r[16];l[0]=r[0]=~0ULL;for(int j=1;j<K;j++){l[j]=l[j-1]&(x<<j);r[j]=r[j-1]&(x>>j);}
     for(int j=0;j<K;j++)dead|=l[j]&r[K-1-j]; dead&=~x&full;}
   int val;
   if(dead){int res=0,st=0;u64 d=dead;while(1){int i=d?__builtin_ctzll(d):n;int l=i-st;u32 sub=(m>>st)&((1u<<l)-1);res^=t[(1u<<l)|sub];if(!d)break;d&=d-1;st=i+1;}val=res;}
   else{u32 seen=0,e=full&~m;while(e){u32 b=e&-e;e^=b;seen|=1u<<t[B|m|b];}val=__builtin_ctz(~seen);}
   t[B|m]=val; if(!m)break; }
  fprintf(stderr,"%d:%d ",n,t[B]);}
 fputs("\n",stderr);FILE*f=fopen(v[3],"wb");fwrite(t.data(),1,t.size(),f);fclose(f);}
