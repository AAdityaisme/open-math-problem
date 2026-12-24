// eventual horizontal period of L(b;x1,0;x2,y2): state = last max(x1,x2) columns mod 2b; checks g is a period and no g/p is.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int g_(int a,int b){return b?g_(b,a%b):a;}
static int exc(int b,int x1,int x2,int y2){
 if(x2%x1==0&&(x2/x1)%2==0&&y2==b)return 1;
 if(x1%x2==0){int k=x1/x2;if(k%2&&(k*y2)%(2*b)==0)return 1;if(k%2==0&&(k*y2)%b==0&&(k*y2/b)%2)return 1;}
 if(x1==1&&x2==1&&y2==b)return 1;
 if(x1==1&&x2==1&&b%2&&(y2==b-1||y2==b+1))return 1;
 if(b==1&&x1%2&&abs(x2-x1)==1&&y2==1)return 1;
 if(b==2&&x1==2&&x2==3&&(y2==1||y2==3))return 1;
 if(b==3&&x1==3&&x2==2&&(y2==1||y2==5))return 1;
 return 0;}
int main(int c,char**v){int b0=atoi(v[1]),b1=atoi(v[2]),X=atoi(v[3]);long n=0,bad=0,und=0;
 for(int b=b0;b<=b1;b++)for(int x1=1;x1<=X;x1++)for(int x2=1;x2<=X;x2++){if(g_(x1,x2)>1)continue;
 for(int y2=1;y2<2*b;y2++){if(g_(b,y2)>1||exc(b,x1,x2,y2))continue;
  int W=2*b,T=W*(x1+x2)/g_(W,y2),m=x1>x2?x1:x2;n++;
  long H=3L*T+m;int done=0;
  for(int t=0;t<6&&!done;t++,H*=3){
   unsigned char*C=malloc(H*W);
   for(long x=0;x<H;x++)for(int y=0;y<W;y++){int s=0;if(y>=b)s|=1<<C[x*W+y-b];if(x>=x1)s|=1<<C[(x-x1)*W+y];if(x>=x2)s|=1<<C[(x-x2)*W+(y+y2)%W];int k=0;while(s>>k&1)k++;C[x*W+y]=k;}
   if(!memcmp(C+(H-m)*W,C+(H-m-T)*W,(size_t)m*W)){done=1;
    for(int p=2;p<=T;p++)if(T%p==0){int pr=1;for(int q=2;q*q<=p;q++)if(p%q==0)pr=0;if(pr&&!memcmp(C+(H-m)*W,C+(H-m-T/p)*W,(size_t)m*W)){bad++;printf("BAD %d %d %d %d T=%d p=%d\n",b,x1,x2,y2,T,p);}}}
   free(C);}
  if(!done){und++;printf("UND %d %d %d %d\n",b,x1,x2,y2);}
 }}
 printf("b%d-%d X%d n=%ld bad=%ld und=%ld\n",b0,b1,X,n,bad,und);}
