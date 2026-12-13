/* limit_tail: estimate the LIMIT LAW tail  delta(K) = density of primes p = 1 (mod 24) with key(p) > K
 * for K far beyond what direct sampling reaches, by multilevel splitting (subset simulation).
 *
 * By Theorem 2 (PNT in arithmetic progressions) delta(K) is the probability that a uniformly random unit u mod L,
 * u = 1 (mod 24), avoids S_m for every modulus m <= K.  A uniform unit mod L is the same as independent uniform units
 * modulo each prime power l^E dividing L (CRT), so the state of a "particle" is one residue per prime l.
 *
 * Levels K_1 < K_2 < ...:  delta(K_{j+1}) = delta(K_j) * P(key > K_{j+1} | key > K_j).  At each level the particles are
 * (approximately) uniform conditioned on key > K_j; the survivors of the next threshold are resampled and moved by
 * Metropolis sweeps (resample one prime's residue, accept iff the particle still has key > threshold), which leaves the
 * conditioned uniform law invariant.  Independent replicas give the error bar.
 *
 * usage: limit_tail NPART SWEEPS REPLICAS THREADS SEED levels.txt out.txt      (reads keytab.bin) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
typedef uint64_t u64; typedef uint32_t u32;
#define MAXF 8
static u32 NM,*MOD; static uint8_t **BIT;
static int NPR; static u32 *PR, *PE;                 /* primes, top prime power l^E */
static int *MNF; static int (*MFP)[MAXF]; static u32 (*MFQ)[MAXF]; static u32 (*MFC)[MAXF];   /* per modulus: factor prime idx, q=l^a, CRT coef */
static int **PM; static int *PMN;                    /* per prime: list of modulus indices (ascending) */
static int NL; static u32 *LEV; static int NPART,SWEEPS,REPL,NT; static u64 SEED;
static double **RES;                                 /* RES[replica][level] = log delta(K_level) (or -inf) */
static u64 powmod(u64 a,u64 e,u64 m){ u64 r=1; a%=m; while(e){ if(e&1) r=r*a%m; a=a*a%m; e>>=1; } return r; }
static u64 inv(u64 a,u64 q,u64 l){ /* inverse of a mod q = l^k : a^(phi-1) */ u64 phi=q/l*(l-1); return powmod(a,phi-1,q); }
typedef struct { u64 s; } rng; static inline u64 rnd(rng *r){ u64 z=(r->s+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
static inline u32 runit(rng *r,int p){ u32 l=PR[p],q=PE[p];
  if(l==2) return 1+8*(u32)(rnd(r)%(q/8)); if(l==3) return 1+3*(u32)(rnd(r)%(q/3));
  for(;;){ u32 x=(u32)(rnd(r)%q); if(x%l) return x; } }
static inline int hit(const uint16_t *x,int i){ u32 m=MOD[i]; u64 r=0; for(int j=0;j<MNF[i];j++) r+=(u64)(x[MFP[i][j]]%MFQ[i][j])*MFC[i][j]; r%=m; return (BIT[i][r>>3]>>(r&7))&1; }
/* any hit among moduli with index in [i0,i1) ? */
static inline int anyhit(const uint16_t *x,int i0,int i1){ for(int i=i0;i<i1;i++) if(hit(x,i)) return 1; return 0; }
static int idx_upto(u32 K){ int lo=0,hi=NM; while(lo<hi){ int md=(lo+hi)/2; if(MOD[md]<=K) lo=md+1; else hi=md; } return lo; }   /* #moduli <= K */
static void *work(void *arg){ long id=(long)arg;
  uint16_t *X=malloc((size_t)NPART*NPR*2), *Y=malloc((size_t)NPART*NPR*2); int *alive=malloc(NPART*sizeof(int)); int *ord=malloc(NPR*sizeof(int));
  for(int rep=id;rep<REPL;rep+=NT){ rng r={SEED*1000003ULL+rep*7919ULL+17}; double logd=0; int dead=0;
    for(int k=0;k<NPART;k++) for(int p=0;p<NPR;p++) X[(size_t)k*NPR+p]=(uint16_t)runit(&r,p);
    int iprev=0;
    for(int L=0;L<NL;L++){ int icur=idx_upto(LEV[L]);
      if(dead){ RES[rep][L]=-INFINITY; continue; }
      int na=0; for(int k=0;k<NPART;k++) if(!anyhit(X+(size_t)k*NPR,iprev,icur)) alive[na++]=k;
      if(na==0){ dead=1; RES[rep][L]=-INFINITY; continue; }
      logd+=log((double)na/NPART); RES[rep][L]=logd;
      if(L==NL-1) break;
      /* resample survivors to NPART particles */
      for(int k=0;k<NPART;k++){ int src=alive[rnd(&r)%na]; memcpy(Y+(size_t)k*NPR,X+(size_t)src*NPR,(size_t)NPR*2); }
      { uint16_t *t=X; X=Y; Y=t; }
      /* Metropolis sweeps: target = uniform conditioned on no hit among moduli <= LEV[L] */
      int nrel=0; for(int p=0;p<NPR;p++) if(PMN[p]>0 && MOD[PM[p][0]]<=LEV[L]) ord[nrel++]=p;
      for(int k=0;k<NPART;k++){ uint16_t *x=X+(size_t)k*NPR;
        for(int s=0;s<SWEEPS;s++){ for(int a=nrel-1;a>0;a--){ int b=(int)(rnd(&r)%(a+1)); int t=ord[a]; ord[a]=ord[b]; ord[b]=t; }
          for(int a=0;a<nrel;a++){ int p=ord[a]; uint16_t old=x[p]; x[p]=(uint16_t)runit(&r,p); int bad=0;
            for(int j=0;j<PMN[p];j++){ int i=PM[p][j]; if(i>=icur) break; if(hit(x,i)){ bad=1; break; } }
            if(bad) x[p]=old; } }
        /* primes not yet relevant are refreshed so that they are exactly uniform when they first matter */
        for(int p=0;p<NPR;p++) if(!(PMN[p]>0 && MOD[PM[p][0]]<=LEV[L])) x[p]=(uint16_t)runit(&r,p); }
      iprev=icur; } }
  free(X); free(Y); free(alive); free(ord); return 0; }
int main(int argc,char **argv){ if(argc<8){ fprintf(stderr,"usage\n"); return 1; }
  NPART=atoi(argv[1]); SWEEPS=atoi(argv[2]); REPL=atoi(argv[3]); NT=atoi(argv[4]); SEED=strtoull(argv[5],0,10); if(NT<1||NT>64||NPART<1||REPL<1) return 1;
  FILE *t=fopen("keytab.bin","rb"); if(!t){ fprintf(stderr,"no keytab.bin\n"); return 1; } if(fread(&NM,4,1,t)!=1) return 1; MOD=malloc(4*NM); BIT=malloc(sizeof(*BIT)*NM);
  for(u32 i=0;i<NM;i++){ if(fread(&MOD[i],4,1,t)!=1) return 1; size_t nb=(MOD[i]+7)/8; BIT[i]=malloc(nb); if(fread(BIT[i],1,nb,t)!=nb) return 1; } fclose(t);
  FILE *lf=fopen(argv[6],"r"); if(!lf) return 1; LEV=malloc(4*4096); NL=0; { unsigned v; while(fscanf(lf,"%u",&v)==1 && NL<4096){ if(v>MOD[NM-1]){ fprintf(stderr,"level %u beyond table\n",v); return 1; } LEV[NL++]=v; } } fclose(lf);
  /* primes dividing some modulus, with top power; always include 2 (>=8) and 3 (>=3) */
  u32 MM=MOD[NM-1]; u32 *top=calloc(MM+1,4); top[2]=8; top[3]=3;
  for(u32 i=0;i<NM;i++){ u32 m=MOD[i]; for(u32 l=2;l*l<=m;l++) if(m%l==0){ u32 q=1; while(m%l==0){ m/=l; q*=l; } if(q>top[l]) top[l]=q; } if(m>1 && m>top[m]) top[m]=m; }
  int *pidx=malloc((MM+1)*sizeof(int)); NPR=0; for(u32 l=2;l<=MM;l++) if(top[l]) NPR++; PR=malloc(4*NPR); PE=malloc(4*NPR); NPR=0;
  for(u32 l=2;l<=MM;l++) if(top[l]){ if(top[l]>65535){ fprintf(stderr,"prime power too large\n"); return 1; } pidx[l]=NPR; PR[NPR]=l; PE[NPR]=top[l]; NPR++; }
  MNF=calloc(NM,sizeof(int)); MFP=malloc(sizeof(*MFP)*NM); MFQ=malloc(sizeof(*MFQ)*NM); MFC=malloc(sizeof(*MFC)*NM); PMN=calloc(NPR,sizeof(int));
  for(int pass=0;pass<2;pass++){ if(pass==1){ PM=malloc(sizeof(int*)*NPR); for(int p=0;p<NPR;p++){ PM[p]=malloc(sizeof(int)*(PMN[p]+1)); PMN[p]=0; } }
    for(u32 i=0;i<NM;i++){ u32 m=MOD[i],rem=m; int nf=0;
      for(u32 l=2;l*l<=rem;l++) if(rem%l==0){ u32 q=1; while(rem%l==0){ rem/=l; q*=l; } if(pass==0){ if(nf>=MAXF) return 1; MFP[i][nf]=pidx[l]; MFQ[i][nf]=q; u64 c=m/q; MFC[i][nf]=(u32)(c*inv(c%q,q,l)%m); nf++; PMN[pidx[l]]++; } else PM[pidx[l]][PMN[pidx[l]]++]=i; }
      if(rem>1){ u32 l=rem,q=rem; if(pass==0){ if(nf>=MAXF) return 1; MFP[i][nf]=pidx[l]; MFQ[i][nf]=q; u64 c=m/q; MFC[i][nf]=(u32)(c*inv(c%q,q,l)%m); nf++; PMN[pidx[l]]++; } else PM[pidx[l]][PMN[pidx[l]]++]=i; }
      if(pass==0) MNF[i]=nf; } }
  RES=malloc(sizeof(double*)*REPL); for(int r=0;r<REPL;r++) RES[r]=calloc(NL,sizeof(double));
  pthread_t th[64]; for(long i=0;i<NT;i++) pthread_create(&th[i],0,work,(void*)i); for(int i=0;i<NT;i++) pthread_join(th[i],0);
  FILE *o=fopen(argv[7],"w"); if(!o) return 1; fprintf(o,"# K  mean_log10_delta  sd_log10_over_replicas  replicas_alive  delta_from_mean_of_replicas\n");
  for(int L=0;L<NL;L++){ double s=0,s2=0,sm=0; int n=0; for(int r=0;r<REPL;r++) if(isfinite(RES[r][L])){ double v=RES[r][L]/log(10); s+=v; s2+=v*v; n++; } for(int r=0;r<REPL;r++) sm+=isfinite(RES[r][L])?exp(RES[r][L]):0; sm/=REPL;
    double mean=n?s/n:NAN, sd=n>1?sqrt(fmax(0,(s2-n*mean*mean)/(n-1))):NAN; fprintf(o,"%u %.4f %.4f %d %.6e\n",LEV[L],mean,sd,n,sm); printf("%u %.4f %.4f %d %.6e\n",LEV[L],mean,sd,n,sm); }
  fclose(o); return 0; }
