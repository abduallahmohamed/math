/* All r = 253 + 306 i in a specified interval, including composite r.
   The final list still needs primality of p and unrestricted tests at 3,7. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <assert.h>
#include <inttypes.h>
typedef uint64_t U;
enum {LIMIT=180000,CHUNK=524288};
static const U D=425675191, A=10216204584, B=8446731241;
static unsigned char composite[LIMIT+1],reject[CHUNK],kind[CHUNK];
static U rem[CHUNK];
static U power(U x,int e,int m){
 U a=1;
 for(;e;e/=2,x=x*x%m)if(e&1)a=a*x%m;
 return a;
}
static int start(U a,U b,int s,U lo){
 if(a%s==0){
   if(b%s==0)return -1;
   return CHUNK;
 }
 return ((s-b%s)*power(a%s,s-2,s)+s-lo%s)%s;
}
static void strike(U a,U b,int s,U lo,int n,int mask){
 int j=start(a,b,s,lo);
 assert(j>=0);
 for(;j<n;j+=s)reject[j]|=mask;
}
int main(int argc,char**argv){
 assert(argc==3 || argc==4);
 U lo=strtoull(argv[1],NULL,10),hi=strtoull(argv[2],NULL,10);
 assert(lo<hi && hi<=100000000 && 253+306*hi<(U)LIMIT*LIMIT);
 assert((4*D*253-1)==B*51 && A==24*D);
 for(int s=2;s*s<=LIMIT;s++)if(!composite[s])
   for(int j=s*s;j<=LIMIT;j+=s)composite[j]=1;
 U cnt[2][4]={{0}};
 for(U i=lo;i<hi;i+=CHUNK){
   int n=hi-i>CHUNK?CHUNK:(int)(hi-i);
   for(int j=0;j<n;j++){rem[j]=253+306*(i+j);reject[j]=kind[j]=0;}
   for(int s=5;s<=LIMIT;s++)if(!composite[s]){
     int j=start(306,253,s,i);assert(j>=0);
     int a=s%51;
     if(s==7 || s==151 || (a!=1 && a!=7 && a!=49)){
       for(;j<n;j+=s)reject[j]|=1;
     }else for(;j<n;j+=s){
       do{rem[j]/=s;kind[j]+=a==7?1:(a==49?8:0);}while(rem[j]%s==0);
     }
     strike(A,B,s,i,n,2);
     for(int q=3;q<=7;q+=4)if(s!=q && power(s%q,(q-1)/2,q)==q-1){
       strike(A/4,(B+q)/4,s,i,n,q==3?4:8);
       strike(q*(A/4),(q*B+1)/4,s,i,n,q==3?4:8);
     }
   }
   for(int j=0;j<n;j++)if(!(reject[j]&1)){
      int a=rem[j]%51;
      if(a!=1 && a!=7 && a!=49)continue;
      int code=kind[j]+(a==7?1:(a==49?8:0));
      assert(code==2 || code==8);
      int h=code==2;
      cnt[h][0]++;
      if(reject[j]&2)continue;
      cnt[h][1]++;
      if(argc==4)printf("%" PRIu64 " %d %d\n",i+j,h,reject[j]);
      if(reject[j]&4)continue;
      cnt[h][2]++;
      if(reject[j]&8)continue;
      cnt[h][3]++;
      if(argc==3)printf("%" PRIu64 " %d\n",i+j,h);
   }
 }
 for(int h=0;h<2;h++)fprintf(stderr,"pattern %d eligible, pass p, pass 3, pass 7: %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",h,cnt[h][0],cnt[h][1],cnt[h][2],cnt[h][3]);
}
