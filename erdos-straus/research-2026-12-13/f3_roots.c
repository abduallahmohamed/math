// Reconstruct the full list of candidate (x,D) via digit lifting.
// For degree <= 11, R <= 13^11 and products of three R-sized terms fit signed 128 bits.
#include <stdint.h>
#include <stdio.h>
#include <assert.h>
typedef long long I;
typedef __int128 W;
static I inv(I n,I m){
 I u=1,v=0,x=m;
 while(x){I q=n/x,r=n%x;I g=u-q*v;u=v;v=g;n=x;x=r;}
 assert(n==1);
 return (u%m+m)%m;
}
static I power(I p,int k){I h=1;while(k--)h*=p;return h;}
static I root(I D,I A,I B,I p,I pe){
 if(pe==1)return 0;
 I coef=4*D*A, x=1;
 while(x<p && (coef*x*x+B)%p)x++;
 if(x==p)return -1;
 I slope=inv(2*coef*x%p,p);
 for(I d=p;d<pe;d*=p){
  W w=(W)coef*x*x+B;
  assert(w%d==0);
  I j=(p-(w/d%p)*slope%p)%p;
  x+=j*d;
 }
 assert(((W)coef*x*x+B)%pe==0);
 return x;
}
static void emit(int k,int i,int side,I x,I D,I a,I b){
 W t=(W)4*D*x*x;
 assert((t*(side?2:1)+(side?1:2))%a==0);
 assert((t*(side?15:1)+(side?1:15))%b==0);
 printf("%d %d %d %lld %lld\n",k,i,side,x,D);
}
int main(void){
 for(int k=1;k<=11;k+=2)for(int i=0;i<=k;i++){
  I a=power(11,i),b=power(13,k-i),R=a*b,ab=inv(a,b);
  // A different split from the Python sweep.
  I L=1;
  while(3*(L+1)*(L+1)<R)L++;
  for(int side=0;side<=1;side++){
   I U=side?inv(2,a):2%a,V=side?inv(15,b):15%b;
   I h=(R-U-((W)a*ab*(V-U)%R)+R)%R;
   for(I x=1;x<=L;x++){
    if((a>1 && x%11==0)||(b>1 && x%13==0))continue;
    I D=(W)h*inv(4*x*x%R,R)%R;
    if((W)2*x*D<R)emit(k,i,side,x,D,a,b);
   }
   for(I D=1;2*D*(L+1)<R;D++){
    if((a>1 && D%11==0)||(b>1 && D%13==0))continue;
    I u=root(D,side?2:1,side?1:2,11,a);
    if(u<0)continue;
    I v=root(D,side?15:1,side?1:15,13,b);
    if(v<0)continue;
    for(int e=0;e<(a==1?1:2);e++)for(int f=0;f<(b==1?1:2);f++){
     I r=e?a-u:u,s=f?b-v:v;
     I x=(r+(W)a*ab*(s-r)%R+R)%R;
     if(x>L && (W)2*x*D<R)emit(k,i,side,x,D,a,b);
    }
   }
  }
 }
}
