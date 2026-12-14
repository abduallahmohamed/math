// Independent verification using all divisors of H squared modulo q.
// No primality tests, numerical approximations or external libraries.
#include <cassert>
#include <cstdio>
#include <vector>
using I=long long;
I inv(I x,I m){
 I a=1,b=0,y=m;
 while(y){I k=x/y,r=x-k*y,t=a-k*b;x=y;y=r;a=b;b=t;}
 assert(x==1);return (a%m+m)%m;
}
I power(I x,I r){
 I d=1;while(x%r==0){x/=r;d*=r;}return d;
}
void extend(std::vector<I>& D,I r,I e,I q){
 auto n=D.size();
 for(I k=0;k<2*e;++k)for(size_t i=0;i<n;++i)D.push_back(D[i+k*n]*(r%q)%q);
}
I first(I u,I v,I K){
 std::vector<I> D;
 for(I q=3;q<=K;q+=4){
  I a=power(q,11),b=power(q,13),c=q/a/b;
  I p=((u%a)*(q/a)*inv(q/a,a)+(v%b)*(q/b)*inv(q/b,b)+(q/c)*inv(q/c,c))%q;
  assert(p%a==u%a && p%b==v%b && p%c==1%c);
  for(int j=0;j<2;++j){
   I h=(q+1)/4;
   h/=power(h,11)*power(h,13);
   h*=power(j?u*q+1:q+u,11)*power(j?v*q+1:q+v,13);
   I H=h%q,C=(j?1:p)*inv(4*H,q)%q;
   D.clear();D.push_back(1);
   for(I r=2;r*r<=h;++r)if(h%r==0){
    I e=0;while(h%r==0){h/=r;++e;}
    extend(D,r,e,q);
   }
   if(h>1)extend(D,h,1,q);
   I A=(q-H)%q,B=A*p%q;
   for(I m:{1LL,C,inv(C,q)}){
    I x=A*m%q,y=B*m%q;
    for(I d:D)if(d==x||(!j&&d==y))return q;
   }
  }
 }
 return 0;
}
int main(){
 for(auto uv: {std::pair<I,I>{2,1},{2,2},{6,9},{6,22},{2,28},{2,15}}){
  I k=1000003,ans=first(uv.first,uv.second,k);
  printf("%lld %lld through %lld first %lld (0 means none)\n",uv.first,uv.second,k,ans);
 }
}
