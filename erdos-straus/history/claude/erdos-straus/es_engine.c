/* es_engine: Erdős–Straus verification for all n = 1 (mod 24) in [Nlo, Nhi].
 * Candidates are n = r + k*G, r in R (stage-1 survivors mod G).  For each r the engine keeps a bitset over k and
 * ANDs in, for each stage-2 prime q, the q-periodic pattern "n mod q is NOT a solved residue for this r" (tables/masks.bin).
 * Whatever is still alive is handled one by one:
 *    perfect square          -> counted (n = s^2 reduces to s < n)
 *    else small-parameter search over the identity families -> certificate line  "C n fam p1 p2 p3"
 *    else                     -> "U n"  (unresolved here; must be settled separately)
 * usage: es_engine Nlo Nhi threads out_prefix
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#include <stdatomic.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static double now(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec+t.tv_nsec*1e-9; }
static u64 G,NR,*R,P,*Q,*MASK; static int NW[64],OFF[64],ROWW;   /* MASK[r*ROWW + OFF[i] + w] */
static u64 Nlo,Nhi,K0,K1;
#define PA 12                         /* primes handled by dense bit patterns; the rest per candidate */
static u64 NG,*GQ,*GMAG; static uint8_t **GB;                 /* generic primes: solved[n mod q] */
#ifndef KB_LOG
#define KB_LOG 24
#endif
#define KB (1ULL<<KB_LOG)             /* k values per block (KB_LOG >= 6; small values are for boundary tests) */
#define WB (KB/64)
static atomic_ullong nextBlock; static pthread_mutex_t mu=PTHREAD_MUTEX_INITIALIZER; static FILE *certf;
static u64 g_cand=0,g_aliveA=0,g_alive=0,g_sq=0,g_gen=0,g_cert=0,g_unres=0;
static u64 gcd64(u64 a,u64 b){ while(b){ u64 t=a%b; a=b; b=t; } return a; }
static int is_square(u64 n,u64 *s){ u64 r=(u64)sqrtl((long double)n); while((u128)r*r>n) r--; while((u128)(r+1)*(r+1)<=n) r++; *s=r; return r*r==n; }
/* small-parameter search; returns family and parameters, or 0 */
static int deep(u64 n,u64 par[3]){
  for(u64 s=2;s<=60000;s++)                                    /* F1/F2/F6-type with modulus 4AB, A+B = s ... ordered by A*B */
    for(u64 A=1;2*A<=s;A++){ u64 B=s-A; if(gcd64(A,B)!=1) continue; u64 m=4*A*B;
      u64 E=m-(n%m); if(E<=s && s%E==0){ par[0]=A; par[1]=B; par[2]=E; return 1; }            /* F1: n = -E mod 4AB, E | A+B */
    }
  for(u64 B=1;B<=60;B++) for(u64 C=1;C<=60;C++) for(u64 D=1;D<=60;D++){ u64 m=4*B*C*D-1;   /* F3 */
      if((B+(u64)((u128)n*C%m))%m==0){ par[0]=B; par[1]=C; par[2]=D; return 3; } }
  for(u64 A=1;A<=300;A++) for(u64 B=A;B<=300;B++){ u64 m=4*A*B, s=A+B;                     /* F2: n*k = -1 mod 4AB, k | A+B */
      for(u64 k=1;k<=s;k++) if(s%k==0 && ((u64)((u128)n*k%m)+1)%m==0){ par[0]=A; par[1]=B; par[2]=k; return 2; } }
  return 0; }

typedef struct { u64 cand,aliveA,alive,sq,gen,cert,unres; u64 *bits; u64 *pat; } tctx;
static void do_block(tctx *t,u64 kb){
  u64 kend=kb+KB; if(kend>K1) kend=K1; u64 nk=kend-kb, nw=(nk+63)/64;
  for(u64 ri=0;ri<NR;ri++){ u64 r=R[ri]; u64 *bits=t->bits;
    for(u64 i=0;i<PA;i++){ u64 q=Q[i]; const u64 *mk=MASK+ri*ROWW+OFF[i]; u64 g=G%q; u64 res=(r%q+(kb%q)*g)%q; u64 *pat=t->pat;
      for(u64 w=0;w<q;w++){ u64 v=0; for(int j=0;j<64;j++){ if(!((mk[res>>6]>>(res&63))&1)) v|=1ULL<<j; res+=g; if(res>=q) res-=q; } pat[w]=v; }
      if(i==0){ u64 w=0; while(w<nw){ u64 c=nw-w<q?nw-w:q; memcpy(bits+w,pat,c*8); w+=c; } }
      else    { u64 w=0; while(w<nw){ u64 c=nw-w<q?nw-w:q; for(u64 x=0;x<c;x++) bits[w+x]&=pat[x]; w+=c; } }
    }
    if(nk&63) bits[nw-1]&=(1ULL<<(nk&63))-1;
    t->cand+=nk-((kb==K0 && r+kb*G<Nlo)?1:0)-((kend==K1 && r+(kend-1)*G>Nhi)?1:0);   /* count only n inside [Nlo,Nhi] */
    for(u64 w=0;w<nw;w++){ u64 m=bits[w];
      while(m){ int j=__builtin_ctzll(m); m&=m-1; u64 k=kb+w*64+j; u64 n=r+k*G; if(n<Nlo||n>Nhi) continue;
        t->aliveA++; int dead=0;
        for(u64 i=PA;i<P;i++){ u64 q=Q[i]; u64 c=n%q; if((MASK[ri*ROWW+OFF[i]+(c>>6)]>>(c&63))&1){ dead=1; break; } }
        if(dead) continue;
        t->alive++; u64 s; if(is_square(n,&s)){ t->sq++; continue; }
        for(u64 i=0;i<NG;i++){ u64 q=GQ[i]; u64 c=n-(u64)(((u128)n*GMAG[i])>>64)*q; if(c>=q) c-=q; if(GB[i][c]){ dead=1; break; } }
        if(dead){ t->gen++; continue; }
        u64 par[3]; int f=deep(n,par);
        pthread_mutex_lock(&mu);
        if(f){ t->cert++; fprintf(certf,"C %llu %d %llu %llu %llu\n",(unsigned long long)n,f,(unsigned long long)par[0],(unsigned long long)par[1],(unsigned long long)par[2]); }
        else { t->unres++; fprintf(certf,"U %llu\n",(unsigned long long)n); }
        pthread_mutex_unlock(&mu); } } } }
static void *worker(void *a){ (void)a; tctx t; memset(&t,0,sizeof t); t.bits=malloc(WB*8+64); t.pat=malloc(1024*8);
  for(;;){ u64 b=atomic_fetch_add(&nextBlock,1); u64 kb=K0+b*KB; if(kb>=K1) break; do_block(&t,kb); }
  pthread_mutex_lock(&mu); g_cand+=t.cand; g_aliveA+=t.aliveA; g_alive+=t.alive; g_sq+=t.sq; g_gen+=t.gen; g_cert+=t.cert; g_unres+=t.unres; pthread_mutex_unlock(&mu); free(t.bits); free(t.pat); return 0; }
int main(int argc,char **argv){
  if(argc<5){ fprintf(stderr,"usage: %s Nlo Nhi threads out_prefix\n",argv[0]); return 1; }
  Nlo=strtoull(argv[1],0,10); Nhi=strtoull(argv[2],0,10); int nt=atoi(argv[3]);
  FILE *f=fopen("tables/R.bin","rb"); if(!f||fread(&G,8,1,f)!=1||fread(&NR,8,1,f)!=1) return 2; R=malloc(NR*8); if(fread(R,8,NR,f)!=NR) return 2; fclose(f);
  f=fopen("tables/masks.bin","rb"); if(!f||fread(&P,8,1,f)!=1) return 2; Q=malloc(P*8); if(fread(Q,8,P,f)!=P) return 2;
  if(P>64||P<PA||nt<1||nt>64||G%24!=0){ fprintf(stderr,"bad tables or thread count\n"); return 2; }
  ROWW=0; for(u64 i=0;i<P;i++){ NW[i]=(int)((Q[i]+63)/64); OFF[i]=ROWW; ROWW+=NW[i]; }
  MASK=malloc(NR*ROWW*8); if(fread(MASK,8,NR*ROWW,f)!=NR*(u64)ROWW) return 2; fclose(f);
  f=fopen("tables/generic.bin","rb"); if(!f||fread(&NG,8,1,f)!=1) return 2; GQ=malloc(NG*8); GMAG=malloc(NG*8); GB=malloc(NG*sizeof(*GB));
  for(u64 i=0;i<NG;i++){ if(fread(&GQ[i],8,1,f)!=1) return 2; GB[i]=malloc(GQ[i]); if(fread(GB[i],1,GQ[i],f)!=GQ[i]) return 2; GMAG[i]=(~0ULL)/GQ[i]; } fclose(f);
  if(Nhi/G>=((~0ULL)/G)-2){ fprintf(stderr,"range too large for 64 bits\n"); return 3; }
  K0=Nlo/G; K1=Nhi/G+1;
  char name[512]; snprintf(name,sizeof name,"%s.cert",argv[4]); certf=fopen(name,"w"); if(!certf){ fprintf(stderr,"cannot write %s\n",name); return 2; }
  double t0=now(); atomic_store(&nextBlock,0); pthread_t th[64]; for(int i=0;i<nt;i++) pthread_create(&th[i],0,worker,0); for(int i=0;i<nt;i++) pthread_join(th[i],0);
  fclose(certf);
  printf("{\"Nlo\":%llu,\"Nhi\":%llu,\"G\":%llu,\"residues\":%llu,\"primes\":%llu,\"k0\":%llu,\"k1\":%llu,\"candidates\":%llu,\"alive_after_bit_sieve\":%llu,\"alive_after_stage2\":%llu,\"squares\":%llu,\"killed_by_generic\":%llu,\"certified\":%llu,\"unresolved\":%llu,\"threads\":%d,\"seconds\":%.3f}\n",
    (unsigned long long)Nlo,(unsigned long long)Nhi,(unsigned long long)G,(unsigned long long)NR,(unsigned long long)P,(unsigned long long)K0,(unsigned long long)K1,
    (unsigned long long)g_cand,(unsigned long long)g_aliveA,(unsigned long long)g_alive,(unsigned long long)g_sq,(unsigned long long)g_gen,(unsigned long long)g_cert,(unsigned long long)g_unres,nt,now()-t0);
  return 0; }
