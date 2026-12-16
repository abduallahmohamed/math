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
#include <stdlib.h>
static void search(I K,I u,I v){
 I found[8]={0};
 I pairs=0, candidates=0;
 for(I a=1;4*a<=K;a++)for(I b=1;4*a*b<=K;b++){
  I t=a*b;
  I m=4*t,p=rep(m,u,v),q=m-p,w=m-inv(p,m);
    pairs++;
    if((a+b)%q==0)found[1]++;
    if((a+b)%w==0)found[2]++;
    I n=4*t*a+1;
    if(n%q==0)found[6]++;
    if(n%w==0 && n/w>m)found[6]++;
    for(I z=q;z<=K/m;z+=m){
     candidates++;
     I P=rep(m*z,u,v);
     if((P+4*a*t+z)%(m*z)==0)found[4]++;
     if((P*a+b)%z==0)found[5]++;
     if((P*P+4*a*t)%z==0)found[7]++;
    }
 }
 printf("K=%lld u=%lld v=%lld pairs=%lld triples=%lld",K,u,v,pairs,candidates);
 for(int f=1;f<=7;f++)if(f!=3)printf(" F%d=%lld",f,found[f]);
 puts("");
}
int main(int argc,char **argv){
 if(argc!=2)return 1;
 I K=atoll(argv[1]);if(K<4||K>1000000000)return 2;
 search(300,337,0);search(300,409,0);search(300,433,0);
 search(K,2,15);
}
