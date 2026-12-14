#include <assert.h>
#include <stdio.h>
typedef long long I;
I inv(I x,I m){
 I a=1,b=0,y=m;
 while(y){I k=x/y,r=x-k*y,t=a-k*b;x=y;y=r;a=b;b=t;}
 assert(x==1);return (a%m+m)%m;
}
I part(I x,I r){
 I d=1;while(x%r==0){x/=r;d*=r;}return d;
}
I rep(I q,I u,I v){
 if(v==0)return u%q;
 I a=part(q,11),b=part(q,13),c=q/a/b;
 I p=((u%a)*(q/a)*inv(q/a,a)+(v%b)*(q/b)*inv(q/b,b)+(q/c)*inv(q/c,c))%q;
 assert(p%a==u%a && p%b==v%b && p%c==1%c);
 return p;
}
#define K 1000003
static I even[K/4+2],odd[K/4+2],neg[K/4+2],rec[K/4+2];
void check(I u,I v,I limit){
 I found[8]={0};
 for(I t=1;4*t-1<=limit;t++){
  even[t]=rep(4*t,u,v);odd[t]=rep(4*t-1,u,v);
  neg[t]=4*t-even[t];rec[t]=4*t-inv(even[t],4*t);
 }
 for(I x=1;4*x-1<=limit;x++)for(I y=1;4*x*y-1<=limit;y++){
  I t=x*y;
  if(4*t<=limit){
   if((x+y)%neg[t]==0)found[1]++;
   if((x+y)%rec[t]==0)found[2]++;
   // F6 with F>4t has complementary shift k=(4xt+1)/F < x+1.
   I n=4*t*x+1;
   if(n%neg[t]==0)found[6]++;
   if(n%rec[t]==0 && n/rec[t]>4*t)found[6]++;
  }
  for(I z=1;4*t*z-1<=limit;z++){
   I w=t*z;
   if((odd[w]*y+x)%(4*w-1)==0)found[3]++;
   if(4*w<=limit){
    I p=even[w];
    if((p+4*x*t+z)%(4*w)==0)found[4]++;
    if((p+z)%(4*t)==0){
     if((p*x+y)%z==0)found[5]++;
     if((p*p+4*x*t)%z==0)found[7]++;
    }
   }
  }
 }
 printf("profile %lld %lld bound %lld family matches",u,v,limit);
 for(int f=1;f<=7;f++)printf(" %lld",found[f]);
 puts("");
 if(u==2 && v==15)for(int f=1;f<=7;f++)assert(!found[f]);
}
int main(void){check(337,0,300);check(409,0,300);check(433,0,300);check(2,1,1000);check(2,2,12003);check(2,15,K);}
