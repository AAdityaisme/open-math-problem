#include <stdio.h>
#include <stdlib.h>
int main(void){long N=700000000;unsigned char*a=malloc(N+1);for(int c=1;c<=2;c++){long R=0,k=0,mx=0;a[0]=1;for(long n=0;n<=N;n++){if(n)a[n]=a[(n-1)/a[n-1]]+c;if(a[n]>mx){mx=a[n];if(n!=R||mx!=1+c*k){printf("c=%d FAIL n=%ld\n",c,n);return 1;}printf("%ld ",n);R=mx*R+1;k++;}}printf(" next=%ld ok c=%d\n",R,c);}return 0;}
