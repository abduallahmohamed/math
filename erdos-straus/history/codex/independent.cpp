// Independent scan. Sieve all eligible primes, then fully factor small shifts by trial division.
// Enumerate all disjoint allocations to A and B, allowing unused occurrences.
#include <cstdio>
#include <cassert>
#include <vector>
#include <cstdint>
#include <algorithm>
using namespace std;
using num=int64_t;
const int R=1000000;
static bool composite[R+1];
static vector<int> primes;
vector<num> fac(num n){
 vector<num> v;
 for(num d:primes){
  if(d*d>n)break;
  while(n%d==0){v.push_back(d);n/=d;}
 }
 if(n>1)v.push_back(n);
 return v;
}
bool test(const vector<num>& v,int k,int a,int b,int q,int p,bool twist){
 if((a+b)%q==0 || (twist && (a+p*b)%q==0))return true;
 if(k==(int)v.size())return false;
 int z=v[k]%q;
 if(z!=1 && (test(v,k+1,(a*z)%q,b,q,p,twist)||test(v,k+1,a,(b*z)%q,q,p,twist)))return true;
 return test(v,k+1,a,b,q,p,twist);
}
bool early(num p){
 for(num n:{(p+1)/2,p+4})for(num r:fac(n))if(r%4==3)return true;
 return false;
}
int main(){
 const num N=3000000000LL;
 const int M=(N-1)/24+1;
 vector<unsigned char> s(M);
 s[0]=1;
 for(int r=2;r<=R;r++)if(!composite[r]){
  primes.push_back(r);
  for(num u=(num)r*r;u<=R;u+=r)composite[u]=true;
  if(r<=3 || (num)r*r>N)continue;
  for(num k=((num)r*r-1)/24;k<M;k+=r)s[k]=1;
 }
 int n=0;for(int k=1;k<M;k++)if(!s[k])n++;
 printf("Eligible %d\n",n);
 // Mark by testing the actual six short linear expressions over each full residue period.
 for(int r:primes){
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
   auto v=fac((p+q)/4);
   bool hit=test(v,0,1,1,q,p%q,false)||test(fac((q*p+1)/4),0,1,1,q,p%q,false);
   if(!ans[2]&&(hit||test(v,0,1,1,q,p%q,true)))ans[2]=q;
   if(hit&&!ans[1])ans[1]=q;
   if(hit&&!composite[q]){ans[0]=q;break;}
  }
  assert(ans[0] && ans[1] && ans[2]);
  if(ans[0]>107||ans[1]>59||ans[2]>47)printf("record %lld %d %d %d\n",(long long)p,ans[0],ans[1],ans[2]);
  for(int i=0;i<3;i++)counts[i][ans[i]]++;
  tot++;
 }
 for(int q:{31,43,47,51,55,59,71,107,131}){
  printf("%d",q);
  for(int i=0;i<3;i++){int t=0;for(int j=q+1;j<=131;j++)t+=counts[i][j];printf(" %d",t);}
  puts("");
 }
}
