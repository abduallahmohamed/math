// Independent scan. Sieve all eligible primes, then fully factor small shifts by trial division.
// Enumerate all disjoint allocations to A and B, allowing unused occurrences.
#include <stdio.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <assert.h>
typedef int64_t num;
#define R 4000000
typedef struct {num a[64];int size;} List;
static int primes[350000],np;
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
 for(int r=2;r<=R;r++)if(!composite[r]){
  primes[np++]=r;
  for(num u=(num)r*r;u<=R;u+=r)composite[u]=true;
 }
 long long p;
 while(scanf("%lld",&p)==1){
  assert(p>=25 && p<=100000000000LL && p%24==1);
  if(early(p))continue;
  int a=0,b=0,c=0;
  for(int q=3;q<=511;q+=4){
   List v=fac((p+q)/4);
   bool hit=test(&v,0,1,1,q,p%q,false);
   if(!hit){List w=fac((q*p+1)/4);hit=test(&w,0,1,1,q,p%q,false);}
   if(!c&&(hit||test(&v,0,1,1,q,p%q,true)))c=q;
   if(!b&&hit)b=q;
   if(!composite[q]&&hit){a=q;break;}
  }
  if((!a||a>31)&&fac(p).size==1)printf("%lld %d %d %d\n",p,a,b,c);
 }
}
