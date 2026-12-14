// Separate reconstruction: mark k with elementary congruence tests,
// then certify divisors by exponent counts. Reads no input tables.
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <stdint.h>
#define N 100000000000LL
#define ROOT 1200000
#define S 524288
static int composite[ROOT+1],pr[110000],np;
static int bad[5001][20],nb[5001];
static unsigned char skip[S];
static int small(long long p,int r) {
 if(p%r==0)return 1;
 if(r%4==3 && ((p+1)%r==0 || (p+4)%r==0))return 1;
 for(int q=3;q<=31;q+=4){
  long long x=(p+q)/4,y=(p*q+1)/4;
  if(x%r && y%r)continue;
  for(int a=1;a<=6;a++)for(int b=1;a*b<=6;b++)
   if(6%(a*b)==0 && ((q+1)/4)%(a*b)==0 && (a*r+b)%q==0)return 1;
 }
 return 0;
}
static int forbidden(long long n){
 for(int i=0;i<np && (long long)pr[i]*pr[i]<=n;i++){
  int t=pr[i]; if(n%t)continue;
  if(t%4==3)return 1;
  do{n/=t;}while(n%t==0);
 }
 return n%4==3;
}
static int match(int q,long long n,int p){
 // A/B for AB|n is the same as d/n for d|n², modulo q.
 int tar=(q-n%q)%q,alt=p?(q-(p*(n%q))%q)%q:tar;
 unsigned long long bits=2,goal=(1ULL<<tar)|(1ULL<<alt);
 if(bits&goal)return 1;
 for(int i=0;n>1;++i){
  assert(i<np);
  long long r=pr[i]; if(r*r>n)r=n;
  if(n%r)continue;
  int e=0;
  while(n%r==0){e+=2;n/=r;}
  unsigned long long t=bits;
  while(t){
   int j=__builtin_ctzll(t); t&=t-1;
   for(int v=1;v<=e;v++){
    j=(j*r)%q;bits|=1ULL<<j;
   }
  }
  if(bits&goal)return 1;
 }
 return 0;
}
int main(){
 for(int r=2;r<=ROOT;r++)if(!composite[r]){
  pr[np++]=r;
  for(long long x=(long long)r*r;x<=ROOT;x+=r)composite[x]=1;
  if(r<5||r>5000)continue;
  for(int k=0;k<r;k++)if(small(24LL*k+1,r)){
   assert(nb[r]<20);bad[r][nb[r]++]=k;
  }
 }
 const long long end=(N-1)/24;
 int candidates=0;
 for(long long b=0;b<=end;b+=S){
  for(int i=0;i<S;i++)skip[i]=0;
  for(int i=2;pr[i]<=5000;i++){
   int r=pr[i],s=b%r;
   for(int j=0;j<nb[r];j++)
    for(int k=(bad[r][j]+r-s)%r;k<S;k+=r)skip[k]=1;
  }
  for(int i=0;i<S && b+i<=end;i++)if(!skip[i]){
   long long p=24*(b+i)+1;
   if(p<5001)continue;
   candidates++;
   if(forbidden((p+1)/2)||forbidden(p+4))continue;
   int q;
   for(q=3;q<=55;q+=4)
    if(match(q,(p+q)/4,p%q)||match(q,(p*q+1)/4,0))break;
   if(q<=31)continue;
   int prime=1;
   for(int j=0;(long long)pr[j]*pr[j]<=p;j++)if(p%pr[j]==0){prime=0;break;}
   if(prime)printf("%lld %d\n",p,q);
  }
 }
 fprintf(stderr,"Candidates %d\n",candidates);
}
