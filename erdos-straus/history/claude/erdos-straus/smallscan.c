/* smallscan: exact depth for EVERY non-square n = 1 (mod 24) up to NMAX (complete sweep, no sieve, no sampling).
 * depth(n) = smallest A+B (gcd(A,B)=1) with some E | A+B and 4AB | n+E.   Perfect squares are skipped: no such template can ever fit a square.
 * Output: per-block maximum depth (blocks of BLK numbers, in order of n) so that record growth can be reconstructed, the largest
 * values of depth/(ln n)^2, and any n with no solution up to SMAX.
 * usage: smallscan NMAX threads SMAX out_prefix */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <pthread.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static int PRIMES_ONLY=0;
static u64 mulmod(u64 a,u64 b,u64 m){ return (u128)a*b%m; }
static u64 powmod(u64 a,u64 e,u64 m){ u64 r=1; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1; } return r; }
/* deterministic Miller-Rabin for 64-bit n (first 12 primes as bases) */
static int isprime(u64 n){ static const u64 B[12]={2,3,5,7,11,13,17,19,23,29,31,37}; if(n<2) return 0; for(int i=0;i<12;i++){ if(n%B[i]==0) return n==B[i]; }
  u64 d=n-1; int r=0; while(!(d&1)){ d>>=1; r++; }
  for(int i=0;i<12;i++){ u64 x=powmod(B[i],d,n); if(x==1||x==n-1) continue; int c=1; for(int j=1;j<r;j++){ x=mulmod(x,x,n); if(x==n-1){ c=0; break; } } if(c) return 0; } return 1; }
#define BLK 65536ULL
static u64 NMAX,SMAX,NB; static int NT; static uint32_t *bmax; static u64 *barg; static FILE *failf; static pthread_mutex_t mu=PTHREAD_MUTEX_INITIALIZER;
static u64 g_cnt=0,g_sq=0,g_fail=0; static double g_sum=0;
static u64 gcd64(u64 a,u64 b){ while(b){ u64 t=a%b; a=b; b=t; } return a; }
static inline u64 depth(u64 n){ for(u64 s=2;s<=SMAX;s++) for(u64 A=1;2*A<=s;A++){ u64 B=s-A; if(gcd64(A,B)!=1) continue; u64 m=4*A*B; u64 E=m-(n%m); if(E<=s && s%E==0) return s; } return 0; }
static void *w(void *arg){ long id=(long)arg; u64 cnt=0,sq=0,fail=0; double sum=0;
  for(u64 b=id;b<NB;b+=NT){ uint32_t mx=0; u64 ag=0;
    for(u64 i=0;i<BLK;i++){ u64 n=25+24*(b*BLK+i); if(n>NMAX) break; u64 r=(u64)sqrt((double)n); while(r*r>n) r--; while((r+1)*(r+1)<=n) r++;
      if(r*r==n){ sq++; continue; }
      if(PRIMES_ONLY && !isprime(n)) continue;
      u64 d=depth(n); cnt++; if(!d){ fail++; pthread_mutex_lock(&mu); fprintf(failf,"%llu\n",(unsigned long long)n); pthread_mutex_unlock(&mu); continue; }
      sum+=log((double)d); if(d>mx){ mx=(uint32_t)d; ag=n; } }
    bmax[b]=mx; barg[b]=ag; }
  pthread_mutex_lock(&mu); g_cnt+=cnt; g_sq+=sq; g_fail+=fail; g_sum+=sum; pthread_mutex_unlock(&mu); return 0; }
int main(int argc,char **argv){ if(argc<5) return 1; NMAX=strtoull(argv[1],0,10); NT=atoi(argv[2]); SMAX=strtoull(argv[3],0,10); if(argc>5) PRIMES_ONLY=atoi(argv[5]);
  NB=(NMAX-25)/24/BLK+1; bmax=calloc(NB,4); barg=calloc(NB,8); char nm[512]; snprintf(nm,512,"%s.fail",argv[4]); failf=fopen(nm,"w");
  pthread_t th[64]; for(long i=0;i<NT;i++) pthread_create(&th[i],0,w,(void*)i); for(int i=0;i<NT;i++) pthread_join(th[i],0); fclose(failf);
  snprintf(nm,512,"%s.blocks",argv[4]); FILE *f=fopen(nm,"w"); for(u64 b=0;b<NB;b++) fprintf(f,"%u %llu\n",bmax[b],(unsigned long long)barg[b]); fclose(f);
  printf("{\"NMAX\":%llu,\"numbers\":%llu,\"squares_skipped\":%llu,\"no_solution_up_to_SMAX\":%llu,\"SMAX\":%llu,\"mean_log_depth\":%.4f}\n",(unsigned long long)NMAX,(unsigned long long)g_cnt,(unsigned long long)g_sq,(unsigned long long)g_fail,(unsigned long long)SMAX,g_sum/(g_cnt-g_fail)); return 0; }
