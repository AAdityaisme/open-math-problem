// max distance over pairs of states, split by the pegs of the top two discs; pegs 0=N1 1=N2 2=parity peg
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
int main(int c,char**v){int n=atoi(v[1]);vector<int>w(n+1,1);for(int i=1;i<=n;i++)w[i]=3*w[i-1];int N=w[n];
vector<array<int,8>>A(N);vector<int>dg(N,0);
for(int s=0;s<N;s++){int top[4]={99,99,99,99},d[20];for(int i=0;i<n;i++){d[i]=s/w[i]%3;int q=d[i]<2?d[i]:2+(i+1)%2;if(top[q]==99)top[q]=i;}
for(int q=0;q<4;q++){int i=top[q];if(i==99)continue;for(int p=0;p<3;p++){if(p==d[i])continue;int r=p<2?p:2+(i+1)%2;if(top[r]>i)A[s][dg[s]++]=s+(p-d[i])*w[i];}}}
int B=n>1?9:3,W=N/B;vector<vector<int>>best(B,vector<int>(B,-1)),bs=best,bt=best;
#pragma omp parallel num_threads(1)
{vector<int>e(N),Q(N);
#pragma omp for schedule(dynamic,64)
for(int s=0;s<N;s++){if(s/w[n-1]==1)continue; // N1<->N2 symmetry
fill(e.begin(),e.end(),-1);int h=0,t=0;Q[t++]=s;e[s]=0;while(h<t){int u=Q[h++];for(int k=0;k<dg[u];k++)if(e[A[u][k]]<0){e[A[u][k]]=e[u]+1;Q[t++]=A[u][k];}}
vector<int>m(B,-1),mt(B);for(int i=0;i<N;i++)if(e[i]>m[i/W]){m[i/W]=e[i];mt[i/W]=i;}
#pragma omp critical
for(int b=0;b<B;b++)if(m[b]>best[s/W][b]){best[s/W][b]=m[b];bs[s/W][b]=s;bt[s/W][b]=mt[b];}}}
auto sh=[&](int s){string r;for(int i=0;i<n;i++)r+="12P"[s/w[i]%3];return r;};
printf("n=%d (top disc last)\n",n);for(int a=0;a<B;a++)for(int b=0;b<B;b++)if(best[a][b]>=0&&a/(B/3)!=b/(B/3))
printf("%s->%s %d  %s %s\n",sh(a*W).substr(n>1?n-2:0).c_str(),sh(b*W).substr(n>1?n-2:0).c_str(),best[a][b],sh(bs[a][b]).c_str(),sh(bt[a][b]).c_str());}
