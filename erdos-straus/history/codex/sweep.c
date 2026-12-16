#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>
#define M 5000
#define CH 524288
static unsigned char hits[M+1][M+1],composite[400001],block[CH];
static int keys[M+1],cnt,ps[400001],np;
static long long hist[M+2][M+2];
int main(int argc,char**argv){
 assert(argc==3);
 long long lo=atoll(argv[1]),hi=atoll(argv[2]);assert(lo>=25&&hi<=100000000000LL);
 int m,r,v;while(scanf("%d%d%d",&m,&r,&v)==3){assert(m<=M&&r<m);hits[m][r]=v;if(!cnt||keys[cnt-1]!=m)keys[cnt++]=m;}
 for(int i=2;i*(long long)i<=hi;i++)if(!composite[i]){
 if(i>=5)ps[np++]=i;
 for(long long j=1LL*i*i;j<=400000;j+=i)composite[j]=1;}
 long long total=0,stop=(hi-1)/24;
 for(long long b=(lo+22)/24;b<=stop;b+=CH){
 memset(block,0,CH);
 for(int k=0;k<np;k++){int p=ps[k]; if(1LL*p*p>24*(b+CH)+1)break;
 long long idx=((long long)(p%24)*p-1)/24;
 long long start=(1LL*p*p-1)/24;
 if(start<b)start=b;
 long long j=start+(idx-start%p+p)%p-b;
 for(;j<CH;j+=p)block[j]=1;}
 for(int j=0;j<CH&&b+j<=stop;j++)if(!block[j]){
 long long n=24*(b+j)+1;int a=M+1,z=M+1;
 for(int i=0;i<cnt;i++){m=keys[i];if(!hits[m][n%m])continue;
 if(z==M+1)z=m;
 if(m%2){a=m;break;}}
 hist[a][z]++;total++;
 }}
 fprintf(stderr,"%lld primes\n",total);
 for(int i=1;i<=M+1;i++)for(int j=1;j<=i;j++)if(hist[i][j])printf("%d %d %lld\n",i,j,hist[i][j]);}
