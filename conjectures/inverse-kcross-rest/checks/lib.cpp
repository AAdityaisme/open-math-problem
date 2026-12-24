// shared lib: val(n,mask) exact SG value, memoised. build: g++ -O2 -shared -fPIC -o lib.so lib.cpp
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
static unordered_map<u64,unsigned char> T;
static inline u64 rev(u64 m,int n){u64 r=0;for(int i=0;i<n;i++)r|=((m>>i)&1)<<(n-1-i);return r;}
static int comp(int n,u64 m);
extern "C" int val(int n,u64 m){
 u64 full=(1ULL<<n)-1,d=((m<<1&m<<2)|(m>>1&m>>2)|(m<<1&m>>1))&~m&full;int r=0,s=0;
 while(1){int i=d?__builtin_ctzll(d):n;int l=i-s;if(l>0)r^=comp(l,(m>>s)&((1ULL<<l)-1));if(!d)break;d&=d-1;s=i+1;}
 return r;}
static int comp(int n,u64 m){
 u64 full=(1ULL<<n)-1;if(m==full)return 0;
 u64 r=rev(m,n);if(r<m)m=r;u64 key=(1ULL<<n)|m;auto it=T.find(key);if(it!=T.end())return it->second;
 u64 seen=0,e=full&~m;while(e){u64 b=e&-e;e^=b;seen|=1ULL<<val(n,m|b);}
 int g=__builtin_ctzll(~seen);T[key]=g;return g;}
