/* Fully factor all entries through the first actual solution. No trial cutoff. */
#include <stdio.h>
#include <assert.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdlib.h>
typedef uint64_t U;
typedef __uint128_t W;
static U gcd(U a,U b){while(b){U r=a%b;a=b;b=r;}return a;}
static U mul(U a,U b,U n){return (U)((W)a*b%n);}
static U power(U a,U e,U n){
 U b=1;for(;e;e>>=1,a=mul(a,a,n))if(e&1)b=mul(a,b,n);
 return b;
}
static int prime(U n){
 static const int bases[]={2,3,5,7,11,13,17,19,23,29,31,37};
 if(n<2)return 0;
 U d=n-1;int s=__builtin_ctzll(d);d>>=s;
 for(int j=0;j<12;j++){
    U a=bases[j];if(n%a==0)return n==a;
    U b=power(a,d,n);if(b==1||b==n-1)continue;
    int ok=0;for(int i=1;i<s;i++){b=mul(b,b,n);if(b==n-1){ok=1;break;}}
    if(!ok)return 0;
 }
 return 1;
}
static U step(U x,U c,U n){return ((W)x*x+c)%n;}
static U rho(U n){
 if(n%2==0)return 2;
 for(U c=1;;c++){
    U x=2,y=2,z=1;
    for(int j=0;j<10000;j++){
       U x0=x,y0=y;
       for(int i=0;i<64;i++){
          x=step(x,c,n);y=step(step(y,c,n),c,n);
          z=mul(z,x>y?x-y:y-x,n);
       }
       U g=gcd(z,n);
       if(g==n){
          for(int i=0;i<64;i++){
             x0=step(x0,c,n);y0=step(step(y0,c,n),c,n);
             U v=gcd(x0>y0?x0-y0:y0-x0,n);
             if(v>1 && v<n)return v;
          }
          break;
       }
       if(g>1)return g;
    }
 }
}
static U arr[70];static int nf;
static void factor(U n){
 if(n==1)return;
 if(prime(n)){assert(nf<70);arr[nf++]=n;return;}
 U d=rho(n);assert(n%d==0 && d>1 && d<n);
 factor(d);factor(n/d);
}
static int inv[52][52];
static int hit(U p,int q,int f){
 U n=f==2?q*(p/4)+(q+1)/4:(p+q)/4;
 nf=0;
 for(U d=2;d<=100;d++)while(n%d==0){arr[nf++]=d;n/=d;}
 factor(n);
 U reachable=2;
 for(int j=0;j<nf;j++){
   int r=arr[j]%q;assert(inv[q][r]);
   U m=reachable;
   while(m){
     int x=__builtin_ctzll(m);m&=m-1;
     reachable|=(1ULL<<(x*r%q))|(1ULL<<(x*inv[q][r]%q));
   }
 }
 if(reachable&(1ULL<<(q-1)))return f;
 if(f==1 && (reachable&(1ULL<<(q-p%q))))return 6;
 return 0;
}
int main(int argc,char**argv){
 (void)argv;assert(argc==1 || argc==2);
 for(int q=3;q<=51;q+=4)for(int x=1;x<q;x++)for(int y=1;y<q;y++)if(x*y%q==1)inv[q][x]=y;
 U i;int h;int mask=0;U counts[2][52]={{0}};
 while(scanf("%" SCNu64 " %d",&i,&h)==2){
    if(argc==2)assert(scanf("%d",&mask)==1);
    assert(i<100000000 && h>=0 && h<=1);
    U p=8446731241ULL+10216204584ULL*i;
    if(!prime(p))continue;
    if(mask&4){counts[h][3]++;continue;}
    int q=3,f=0;
    for(;q<=51;q+=4){
       if(q==7 && (mask&8)){f=-1;break;}
       f=hit(p,q,1);if(!f)f=hit(p,q,2);
       if(f)break;
    }
    assert(q<=51 && f);
    counts[h][q]++;
    if(!mask)printf("%" PRIu64 " %d %d %d\n",i,h,q,f);
 }
 if(argc==2)for(int h=0;h<2;h++)for(int q=3;q<=51;q+=4)fprintf(stderr,"%d %d %" PRIu64 "\n",h,q,counts[h][q]);
}
