// collisions f(f)=g(g), monic deg n over GF(2^k). usage: gfq k n
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int K,Q,N; static unsigned char mul[64][64];
static int gmul_slow(int a,int b,int poly){int r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&Q)a^=poly;}return r;}
typedef struct{uint64_t h1,h2;uint32_t id;} ent;
static int cmp(const void*a,const void*b){const ent*x=a,*y=b;if(x->h1!=y->h1)return x->h1<y->h1?-1:1;if(x->h2!=y->h2)return x->h2<y->h2?-1:1;return x->id<y->id?-1:(x->id>y->id);}
static void decode(uint32_t id,unsigned char*f){for(int i=0;i<N;i++){f[i]=id%Q;id/=Q;}f[N]=1;}
static void comp(unsigned char*f,unsigned char*out){ // out deg N*N
  static unsigned char acc[4200],nw[4200];int dacc=0;acc[0]=f[N];
  for(int k=N-1;k>=0;k--){memset(nw,0,dacc+N+1);for(int i=0;i<=dacc;i++){if(!acc[i])continue;for(int j=0;j<=N;j++)nw[i+j]^=mul[acc[i]][f[j]];}dacc+=N;memcpy(acc,nw,dacc+1);acc[0]^=f[k];}
  memcpy(out,acc,N*N+1);}
int main(int argc,char**argv){K=atoi(argv[1]);N=atoi(argv[2]);Q=1<<K;int polys[]={0,3,7,11,19,37,67};
  for(int a=0;a<Q;a++)for(int b=0;b<Q;b++)mul[a][b]=gmul_slow(a,b,polys[K]);
  uint64_t tot=1;for(int i=0;i<N;i++)tot*=Q;ent*E=malloc(tot*sizeof(ent));unsigned char f[70],F[4200];
  for(uint64_t id=0;id<tot;id++){decode(id,f);comp(f,F);uint64_t h1=1469598103934665603ULL,h2=88172645463325252ULL;
    for(int i=0;i<=N*N;i++){h1=(h1^F[i])*1099511628211ULL;h2=(h2+F[i]+1)*6364136223846793005ULL+1442695040888963407ULL;h2^=h2>>29;}
    E[id].h1=h1;E[id].h2=h2;E[id].id=id;}
  qsort(E,tot,sizeof(ent),cmp);
  uint64_t distinct=0,npairs=0,consth=0,addit=0,other=0;int printed=0;
  for(uint64_t i=0;i<tot;){uint64_t j=i;while(j<tot&&E[j].h1==E[i].h1&&E[j].h2==E[i].h2)j++;distinct++;
    for(uint64_t a=i;a<j;a++)for(uint64_t b=a+1;b<j;b++){npairs++;unsigned char fa[70],fb[70];decode(E[a].id,fa);decode(E[b].id,fb);
      int d=-1;for(int t=N;t>=0;t--)if(fa[t]!=fb[t]){d=t;break;}
      if(d==0){consth++;continue;}
      int ad=1;for(int t=1;t<=N;t++){if((t&(t-1))&&(fa[t]||fb[t]))ad=0;}
      if(ad){addit++;} else {other++; if(printed<40){printed++;printf("NONADD d=%d f=",d);for(int t=N;t>=0;t--)printf("%d ",fa[t]);printf(" g=");for(int t=N;t>=0;t--)printf("%d ",fb[t]);printf("\n");}}
    }
    i=j;}
  printf("GF(%d) n=%d: polys %llu distinct %llu pairs %llu const-h %llu affine-additive %llu other %llu\n",Q,N,(unsigned long long)tot,(unsigned long long)distinct,(unsigned long long)npairs,(unsigned long long)consth,(unsigned long long)addit,(unsigned long long)other);
  return 0;}
