/* Independent sieve of p=24n+1 using only four known factors.
   Each processed branch is checked by counting distinct bases, not occurrences. */
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
typedef long long I;
typedef unsigned long long M;
enum { N=16500000 };
static int sp[N+1],pool[6000],npr,seed[4],q,side,inv[56];
static I bound,seen,probes;
static I gcd(I a,I b){while(b){I t=a%b;a=b;b=t;}return a;}
static int shared(int r){
 if(r<=14)return 1;
 for(int s=3;s<=55;s+=4)if((s*q-1)%(4*r)==0)return 1;
 return 0;
}
static M shift(M set,int r){
 M out=0;
 while(set){out|=1ULL<<((__builtin_ctzll(set)*r)%q);set&=set-1;}
 return out;
}
static void sift(I W,int d){
 int r[20],e[20],k=0,omega=0;
 for(int i=0;i<4;i++){
    if(!k || r[k-1]!=seed[i]){r[k]=seed[i];e[k++]=0;}
    e[k-1]++;omega++;
 }
 int h=1;
 while(d>1){
    int u=sp[d];d/=u;
    if(shared(u)){h*=u;continue;}
    if(u<seed[3])return;
    if(r[k-1]!=u){assert(k<20);r[k]=u;e[k++]=0;}
    e[k-1]++;omega++;
 }
 if(omega<6)return;
 seen++;
 if(k<4)return;
 M any=2,plus=2,one=2,square=2,odd=2;
 for(int i=0;i<k;i++){
    int u=r[i]%q;
    M a=0,b=0,c=0,f=0,g=0;
    int w=1;
    for(int j=0;j<e[i];j++)w=w*inv[u]%q;
    for(int j=-e[i];j<=e[i];j++){
       a|=shift(any,w);
       b|=shift(j<0?plus:one,w);
       if(j>=0)c|=shift(plus,w);
       int cost=(e[i]-j)%2;
       f|=shift(cost?square:odd,w);
       if(!cost)g|=shift(square,w);
       w=w*u%q;
    }
    any=a;one=b;plus=c;odd=f;square=g;
 }
 I p=side==2?(4*W-1)/q:4*W-q;
 for(int unit=0;unit<=1;unit++){
    int hh=1;
    I a=(p-1)/4;
    for(int v=h;v>1;){
       int u=sp[v],b=1;
       while(v%u==0){v/=u;b*=u;}
       if(unit && a%u==0)b=(int)gcd(a,b);
       hh*=b;
    }
    I V=W/h*hh;
    int t=q-inv[4*V%q];
    M target=(1ULL<<t)|(1ULL<<inv[t]);
    if(side==6)target|=1ULL<<(q-1);
    M goals=0;
    for(int x=1;x<=hh;x++)if(hh%x==0)
       for(int y=1;y<=hh/x;y++)if((hh/x)%y==0)
          goals|=shift(target,(x%q)*inv[y%q]%q);
    if((any&goals) && !((one|odd)&goals))
       printf("exact %lld %d %d %d\n",p,q,side,unit);
 }
}
static void build(int depth,int lo,I prod){
 if(depth==4){
    int m=side==6?6:6*q;
    int a=0;
    while((prod*a-(q+1)/4)%m!=0){a++;assert(a<m);}
    assert(bound/prod<=N);
    int low=seed[3]*seed[3];
    for(int t=low+(a+m-low%m)%m;t<=bound/prod;t+=m){
       I W=prod*t;
       I p=side==2?(4*W-1)/q:4*W-q;
       if(p<=55 || gcd(q,p)!=1)continue;
       probes++;
       sift(W,t);
    }
    return;
 }
 for(int i=lo;i<npr;i++){
    int u=pool[i];
    I v=prod;
    for(int j=depth;j<6;j++){if(v>bound/u)return;v*=u;}
    seed[depth]=u;
    build(depth+1,i,prod*u);
 }
}
int main(int argc,char**argv){
 I X=argc==2?atoll(argv[1]):100000000000LL;
 assert(X>55 && X<=100000000000LL);
 for(int i=2;i<=N;i++)if(!sp[i])
   for(int j=i;j<=N;j+=i)if(!sp[j])sp[j]=i;
 for(q=3;q<=55;q+=4){
   for(int i=1;i<q;i++)for(int j=1;j<q;j++)if(i*j%q==1)inv[i]=j;
   npr=0;
   for(int r=17;r<=5000;r++)if(sp[r]==r && q%r && !shared(r))pool[npr++]=r;
   for(side=2;side<=6;side+=4){
     bound=side==2?(q*X+1)/4:(X+q)/4;
     assert(bound/17/17/17/5000/5000/5000==0);
     probes=seen=0;
     build(0,0,1);
     printf("q %d side %d valid %lld probes %lld\n",q,side,seen,probes);fflush(stdout);
   }
 }
}
