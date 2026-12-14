// Sieve p=24k+1 by sufficient witnesses up to q=31.
// Each emitted line is a candidate only. The next stage tests witnesses and primality.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <assert.h>
#include <string.h>
#include <inttypes.h>
#define LIMIT 5000
#define WHEEL 1616615
#define MAXRULES 24
static unsigned char comp[LIMIT+1], wheel[WHEEL];
static int offset[WHEEL],nr[LIMIT],rule[LIMIT][MAXRULES];
static int inv(int a,int r){
 int u=1,b=r,v=0;
 while(b){int c=a/b; int z=a%b;a=b;b=z;z=u-c*v;u=v;v=z;}
 assert(a==1);return (u%r+r)%r;
}
static void add(int r,int x){
 int k=((x-1)%r+r)%r*inv(24,r)%r;
 for(int j=0;j<nr[r];j++)if(rule[r][j]==k)return;
 assert(nr[r]<MAXRULES);rule[r][nr[r]++]=k;
}
int main(int argc,char**argv){
 assert(argc==3);
 int64_t lo=atoll(argv[1]),hi=atoll(argv[2]);assert(lo>=5001&&lo<=hi&&hi<=10000000000000LL);
 for(int r=2;r<=LIMIT;r++)if(!comp[r]){
  for(int i=r*r;i<=LIMIT;i+=r)comp[i]=1;
  if(r<5)continue;
  add(r,0);
  if(r%4==3){add(r,-1);add(r,-4);}
  for(int q=3;q<=31;q+=4){
   if(q%r==0)continue;
   // gcd(6,(q+1)/4) divides both shifts. r coprime to this base.
   int d=6;while(((q+1)/4)%d || 6%d)d--;
   int hit=0;
   for(int a=1;a<=d;a++)for(int b=1;a*b<=d;b++)
    if(d%(a*b)==0 && (r*a+b)%q==0)hit=1;
   if(hit){add(r,-q);add(r,-inv(q,r));}
  }
  if(r<=19)for(int j=0;j<nr[r];j++)for(int k=rule[r][j];k<WHEEL;k+=r)wheel[k]=1;
 }
 int n=0;
 for(int i=0;i<WHEEL;i++)if(!wheel[i])offset[n++]=i;
 fprintf(stderr,"wheel leaves %d/%d\n",n,WHEEL);
 int64_t start=(lo+22)/24,stop=(hi-1)/24,cnt=0;
 for(int64_t base=start/WHEEL*WHEEL;base<=stop;base+=WHEEL){
  unsigned char mark[WHEEL];memset(mark,0,sizeof mark);
  for(int r=23;r<=LIMIT;r++)if(nr[r]){
   int m=base%r;
   for(int j=0;j<nr[r];j++){
    int k=rule[r][j]-m;if(k<0)k+=r;
    for(;k<WHEEL;k+=r)mark[k]=1;
   }
  }
  for(int i=0;i<n;i++)if(!mark[offset[i]]){
   int64_t k=base+offset[i]; if(k<start||k>stop)continue;
   printf("%" PRId64 "\n",24*k+1);cnt++;
  }
 }
 fprintf(stderr,"candidates %" PRId64 "\n",cnt);
}
