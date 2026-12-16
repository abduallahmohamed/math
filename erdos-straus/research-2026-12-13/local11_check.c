// Independent verification using all divisors of H squared modulo q.
// No primality tests, numerical approximations or external libraries.
#include <assert.h>
#include <stdio.h>
typedef long long I;
static I D[1000000];
static int len;
I inv(I x,I m){
 I a=1,b=0,y=m;
 while(y){I k=x/y,r=x-k*y,t=a-k*b;x=y;y=r;a=b;b=t;}
 assert(x==1);return (a%m+m)%m;
}
I power(I x,I r){
 I d=1;while(x%r==0){x/=r;d*=r;}return d;
}
void extend(I r,I e,I q){
 int n=len;assert((1+2*e)*n<1000000);
 for(I k=0;k<2*e;++k)for(size_t i=0;i<n;++i)D[len++]=D[i+k*n]*(r%q)%q;
}
I first(I u,I v,I K){

 for(I q=3;q<=K;q+=4){
  I a=power(q,11),b=power(q,13),c=q/a/b;
  I p=((u%a)*(q/a)*inv(q/a,a)+(v%b)*(q/b)*inv(q/b,b)+(q/c)*inv(q/c,c))%q;
  assert(p%a==u%a && p%b==v%b && p%c==1%c);
  for(int j=0;j<2;++j){
   I h=(q+1)/4;
   h/=power(h,11)*power(h,13);
   I extra=power(j?u*q+1:q+u,11)*power(j?v*q+1:q+v,13);
   assert(extra<=9000000000000000000LL/h);
   h*=extra;
   I H=h%q,C=(j?1:p)*inv(4*H,q)%q;
   len=1;D[0]=1;
   for(I r=2;r*r<=h;++r)if(h%r==0){
    I e=0;while(h%r==0){h/=r;++e;}
    extend(r,e,q);
   }
   if(h>1)extend(h,1,q);
   I A=(q-H)%q,B=A*p%q;
   I T[]={1,C,inv(C,q)};for(int i=0;i<3;++i){I m=T[i];
    I x=A*m%q,y=B*m%q;
    for(int k=0;k<len;++k)if(D[k]==x||(!j&&D[k]==y))return q;
   }
  }
 }
 return 0;
}
int main(void){
 I cases[][3]={{2,1,143},{2,2,11999},{6,9,75},{6,22,1287},{2,28,631559},{2,15,0}};
 for(int i=0;i<6;i++){
  I *uv=cases[i],k=1000003,ans=first(uv[0],uv[1],k);
  printf("%lld %lld through %lld first %lld (0 means none)\n",uv[0],uv[1],k,ans);
  assert(ans==uv[2]);
 }
}
