/* keyscan: all-recipes key for every prime n = 1 (mod 24) up to NMAX.
 * key(n) = smallest modulus m such that n mod m is a residue solved by an identity family F1..F7 of modulus exactly m (table keytab.bin
 * from build_keytab.py).  Output: per block of BLK values n = 25+24k: max key and the prime attaining it; primes with no hit up to the
 * table limit go to .fail.  Also a histogram of keys (.hist).   usage: keyscan NMAX threads out_prefix [NMIN] */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static u64 mulmod(u64 a,u64 b,u64 m){ return (u128)a*b%m; }
static u64 powmod(u64 a,u64 e,u64 m){ u64 r=1; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1; } return r; }
static int isprime(u64 n){ static const u64 B[12]={2,3,5,7,11,13,17,19,23,29,31,37}; if(n<2) return 0; for(int i=0;i<12;i++){ if(n%B[i]==0) return n==B[i]; }
  u64 d=n-1; int r=0; while(!(d&1)){ d>>=1; r++; }
  for(int i=0;i<12;i++){ u64 x=powmod(B[i],d,n); if(x==1||x==n-1) continue; int c=1; for(int j=1;j<r;j++){ x=mulmod(x,x,n); if(x==n-1){ c=0; break; } } if(c) return 0; } return 1; }
#define BLK 65536ULL
static uint32_t NM,*MOD; static uint8_t **BIT; static u64 NMAX,NMIN=0,NB; static int NT; static uint32_t *bmax; static u64 *barg; static FILE *failf;
static u64 B0=0; static pthread_mutex_t mu=PTHREAD_MUTEX_INITIALIZER; static u64 g_cnt=0,g_fail=0,*g_hist; static uint32_t MMAX;
static inline uint32_t key(u64 n){ for(uint32_t i=0;i<NM;i++){ uint32_t m=MOD[i]; uint32_t r=(uint32_t)(n%m); if((BIT[i][r>>3]>>(r&7))&1) return m; } return 0; }
static void *w(void *arg){ long id=(long)arg; u64 cnt=0,fail=0; u64 *hist=calloc(MMAX+1,8);
  for(u64 b=B0+id;b<NB;b+=NT){ uint32_t mx=0; u64 ag=0;
    for(u64 i=0;i<BLK;i++){ u64 n=25+24*(b*BLK+i); if(n>NMAX) break; if(n<NMIN) continue; if(!isprime(n)) continue;
      uint32_t d=key(n); cnt++; if(!d){ fail++; pthread_mutex_lock(&mu); fprintf(failf,"%llu\n",(unsigned long long)n); pthread_mutex_unlock(&mu); continue; }
      hist[d]++; if(d>mx){ mx=d; ag=n; } }
    bmax[b-B0]=mx; barg[b-B0]=ag; }
  pthread_mutex_lock(&mu); g_cnt+=cnt; g_fail+=fail; for(uint32_t i=0;i<=MMAX;i++) g_hist[i]+=hist[i]; pthread_mutex_unlock(&mu); free(hist); return 0; }
int main(int argc,char **argv){ if(argc<4) return 1; NMAX=strtoull(argv[1],0,10); NT=atoi(argv[2]); if(NT<1||NT>64) return 1; if(argc>4) NMIN=strtoull(argv[4],0,10);
  FILE *t=fopen("keytab.bin","rb"); if(!t){ fprintf(stderr,"no keytab.bin\n"); return 1; } if(fread(&NM,4,1,t)!=1) return 1; MOD=malloc(4*NM); BIT=malloc(sizeof(*BIT)*NM);
  for(uint32_t i=0;i<NM;i++){ if(fread(&MOD[i],4,1,t)!=1) return 1; size_t nb=(MOD[i]+7)/8; BIT[i]=malloc(nb); if(fread(BIT[i],1,nb,t)!=nb) return 1; } fclose(t); MMAX=MOD[NM-1];
  g_hist=calloc(MMAX+1,8); NB=(NMAX-25)/24/BLK+1; if(NMIN>25) B0=(NMIN-25)/24/BLK; bmax=calloc(NB-B0,4); barg=calloc(NB-B0,8); char nm[512]; snprintf(nm,512,"%s.fail",argv[3]); failf=fopen(nm,"w"); if(!failf) return 1;
  pthread_t th[64]; for(long i=0;i<NT;i++) pthread_create(&th[i],0,w,(void*)i); for(int i=0;i<NT;i++) pthread_join(th[i],0); fclose(failf);
  snprintf(nm,512,"%s.blocks",argv[3]); FILE *f=fopen(nm,"w"); for(u64 b=0;b<NB-B0;b++) fprintf(f,"%u %llu\n",bmax[b],(unsigned long long)barg[b]); fclose(f);
  snprintf(nm,512,"%s.hist",argv[3]); f=fopen(nm,"w"); for(uint32_t i=0;i<=MMAX;i++) if(g_hist[i]) fprintf(f,"%u %llu\n",i,(unsigned long long)g_hist[i]); fclose(f);
  printf("{\"NMAX\":%llu,\"primes\":%llu,\"no_hit_up_to_table\":%llu,\"table_max_modulus\":%u,\"moduli\":%u}\n",(unsigned long long)NMAX,(unsigned long long)g_cnt,(unsigned long long)g_fail,MMAX,NM); return 0; }
