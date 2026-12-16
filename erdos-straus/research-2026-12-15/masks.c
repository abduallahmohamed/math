/* Search for actual primes with prescribed pairs among N11,M11,N23,M23.
   Sieve a sufficient subclass, then verify all factors of every entry. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <assert.h>
#include <inttypes.h>
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main pattern_main
#include "pattern_exact.c"
#undef main
#pragma GCC diagnostic pop
#define BOUND 15000
#define CHUNK (1<<20)
static unsigned char out[CHUNK],composite[BOUND+1];
struct rule{int r,u;};
static struct rule rules[15*BOUND];
static int nRules;
static int pos(int q,int x){
 if(q==15)return (x==1||x==2||x==4||x==8);
 return power(x,(q-1)/2,q)==1;
}
static int need[12],shift[12];
static U a[12],b[12];
static void setup(int mask,int alt,U *t,U *A){
 *t=0;*A=30;nRules=0;
 int share=mask/16,type=share?(share-1)%3:0,rev=share>=4;
 assert(share<=6 && (!share || (mask&(rev?2:1))));
 int r=alt&1?17:79;
 int z=alt&8?83:37;
 int nx=(alt&2)?(share && !rev?1:6):2;
 int ny=(alt&4)?14:5;
 int mods[]={11,23,r,z,type?169:13,19,41};
 int slopes[]={24,24,22,23,rev?6:114,24,rev?6:114};
 int res[]={(mask&1)?nx-1:0,(mask&4)?ny-1:0,r-1,z-1,mods[4]-5,rev && type==2?12:0,36};
 for(int i=0;i<7;i++){
    if((i==1 && alt&16 && !(mask&4))||(i>=4 && !share)||(i==5 && !rev)||(i==6 && (type!=2 || rev))||(i==2 && (!(mask&2)||rev))||(i==3 && !(mask&8)))continue;
    while((slopes[i]*(*t))%mods[i]!=(U)res[i])*t+=*A;
    *A*=mods[i];
 }
 for(int i=0;i<12;i++){
    int q=3+4*(i/2),h=(q+1)/4;
    int l=(i%2)?q:1;
    int div=h;
    if(i==5 && (mask&2) && !rev)div*=r;
    if(share && i==(rev?5:4))div*=13;
    if(share && i==(rev?8:9))div*=mods[4]*(type==2 && !rev?41:1);
    if(i==11 && (mask&8))div*=z;
    assert(6*l*(*A)%div==0 && (6*l*(*t)+h)%div==0);
    a[i]=6*l*(*A)/div;b[i]=(6*l*(*t)+h)/div;
    need[i]=(i==4 && (mask&1))?2:(i==5 && (mask&2))?6:
            (i==10 && (mask&4))?5:(i==11 && (mask&8))?5:0;
    if(i==4 && (mask&1))need[i]=(share && !rev)?(nx==1?6:1):nx;
    if(i==10 && (mask&4))need[i]=ny;
    if(share && i==(rev?8:9))need[i]=type==1?9:3;
    if(i==5 && (mask&2) && !rev && r==17)need[i]=2;
    shift[i]=q;
 }
 for(int r=2;r<=BOUND;r++)if(!composite[r]){
    for(int j=r+r;j<=BOUND;j+=r)composite[j]=1;
    for(int i=0;i<=12;i++){
       int q=i==12?1:shift[i],x=r%q;
       if(i<12 && (need[i]?(x==1||x==need[i]):pos(q,x)))continue;
       U c=(i==12?24*(*A):a[i])%r,d=(i==12?24*(*t)+1:b[i])%r;
       if(!c){assert(d);continue;}
       rules[nRules++]=(struct rule){r,(r-d)*power(c,r-2,r)%r};
    }
 }
}
static int check(U k){
 for(int i=0;i<12;i++){
    int q=shift[i],z=0;
    nf=0;factor(a[i]*k+b[i]);
    for(int j=0;j<nf;j++){
       int x=arr[j]%q;
       if(need[i]){
          if(x==need[i] && x!=1)z++;
          else if(x!=1)return 0;
       }else if(!pos(q,x))return 0;
    }
    if(need[i]>1 && z!=1)return 0;
 }
 return 1;
}
int main(int argc,char **argv){
 assert(argc==5);
 int mask=atoi(argv[1]);U t,A;
 U start=strtoull(argv[2],0,10),end=strtoull(argv[3],0,10);
 setup(mask,atoi(argv[4]),&t,&A);
 if(end==0)end=(UINT64_MAX-1)/24/A-1;
 if(end>120000000)end=120000000;
 assert((W)24*((W)t+(W)A*end)+1<UINT64_MAX);
 U candidates=0;
 for(U lo=start;lo<end;lo+=CHUNK){
    int size=(end-lo>CHUNK?CHUNK:end-lo);
    for(int j=0;j<size;j++)out[j]=0;
    for(int i=0;i<nRules;i++){
       int r=rules[i].r;
       for(int j=(rules[i].u+r-lo%r)%r;j<size;j+=r)out[j]=1;
    }
    for(int j=0;j<size;j++)if(!out[j]){
       U k=lo+j,p=24*(t+A*k)+1;
       if(p<=BOUND || (!(mask&4) && !pos(23,p%23)) || !pos(7,p%7) || (mask/16!=6 && !pos(19,p%19)))continue;
       candidates++;
       if(prime(p) && check(k)){
          printf("%d %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",mask,p,k,candidates);
          return 0;
       }
    }
 }
 printf("%d 0 %" PRIu64 " %" PRIu64 "\n",mask,end,candidates);
 return 0;
}
