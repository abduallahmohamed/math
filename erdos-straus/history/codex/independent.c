// Independent scan. Sieve all eligible primes, then fully factor small shifts by trial division.
// Enumerate all disjoint allocations to A and B, allowing unused occurrences.
#include <stdio.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <assert.h>
typedef int64_t num;
#define R 1000000
typedef struct {num a[64];int size;} List;
static int primes[100000],np;
static bool composite[R+1];
List fac(num n){
 List v={0};
 for(int i=0;i<np;i++){
  num d=primes[i];
  if(d*d>n)break;
  while(n%d==0){v.a[v.size++]=d;n/=d;}
 }
 if(n>1)v.a[v.size++]=n;
 return v;
}
bool test(const List* v,int k,int a,int b,int q,int p,bool twist){
 if((a+b)%q==0 || (twist && (a+p*b)%q==0))return true;
 if(k==(int)v->size)return false;
 int z=v->a[k]%q;
 if(z!=1 && (test(v,k+1,(a*z)%q,b,q,p,twist)||test(v,k+1,a,(b*z)%q,q,p,twist)))return true;
 return test(v,k+1,a,b,q,p,twist);
}
bool early(num p){
 for(int i=0;i<2;i++){List t=fac(i?p+4:(p+1)/2);for(int j=0;j<t.size;j++)if(t.a[j]%4==3)return true;}
 return false;
}
int main(){
 const num N=3000000000LL;
 const int M=(N-1)/24+1;
 unsigned char *s=calloc(M,1);
 s[0]=1;
 for(int r=2;r<=R;r++)if(!composite[r]){
  primes[np++]=r;
  for(num u=(num)r*r;u<=R;u+=r)composite[u]=true;
  if(r<=3 || (num)r*r>N)continue;
  for(num k=((num)r*r-1)/24;k<M;k+=r)s[k]=1;
 }
 int n=0;for(int k=1;k<M;k++)if(!s[k])n++;
 printf("Eligible %d\n",n);
 // Mark by testing the actual six short linear expressions over each full residue period.
 for(int ii=0;ii<np;ii++){int r=primes[ii];
  if(r<5)continue;
  if(r>1000)break;
  for(int k=0;k<r;k++){
   num p=24*k+1;
   if((r%4==3 && ((p+1)%r==0 || (p+4)%r==0)) ||
      (r%3==2 && ((p+3)%r==0 || (3*p+1)%r==0)) ||
      ((r%7==3||r%7==5||r%7==6) && ((p+7)%r==0 || (7*p+1)%r==0)))
    for(int j=k;j<M;j+=r)s[j]=1;
  }
 }
 int counts[3][132]={},tot=0;
 for(int k=1;k<M;k++)if(!s[k]){
  num p=24LL*k+1;
  if(early(p))continue;
  int ans[3]={0,0,0};
  for(int q=3;q<=131;q+=4){
   List v=fac((p+q)/4),w=fac((q*p+1)/4);
   bool hit=test(&v,0,1,1,q,p%q,false)||test(&w,0,1,1,q,p%q,false);
   if(!ans[2]&&(hit||test(&v,0,1,1,q,p%q,true)))ans[2]=q;
   if(hit&&!ans[1])ans[1]=q;
   if(hit&&!composite[q]){ans[0]=q;break;}
  }
  assert(ans[0] && ans[1] && ans[2]);
  if(ans[0]>107||ans[1]>59||ans[2]>47)printf("record %lld %d %d %d\n",(long long)p,ans[0],ans[1],ans[2]);
  for(int i=0;i<3;i++)counts[i][ans[i]]++;
  tot++;
 }
 int cuts[]={31,43,47,51,55,59,71,107,131};for(int j=0;j<9;j++){int q=cuts[j];
  printf("%d",q);
  for(int i=0;i<3;i++){int t=0;for(int j=q+1;j<=131;j++)t+=counts[i][j];printf(" %d",t);}
  puts("");
 }
}
