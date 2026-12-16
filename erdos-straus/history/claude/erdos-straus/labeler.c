/* labeler: exact hardness labels for a list of n = 1 (mod 24).
 * For every n (one per line on stdin-file) writes CSV:
 *   n, in_R, kill2, killg, is_square, smin, count
 *   in_R      1 if n mod G is one of the stage-1 survivor classes (else stage 1 already solves n)
 *   kill2     index (0..P-1) of the first stage-2 prime whose mask solves n, -1 if none          (only meaningful if in_R)
 *   killg     first generic prime that solves n, 0 if none
 *   smin      smallest s = A+B with gcd(A,B)=1, E | s, n = -E (mod 4AB)  (family-1 solution), searched up to SMAX; 0 if none
 *   count     number of such family-1 solutions (A<=B) with s <= SCOUNT
 * smin does not depend on search order (it is a minimum); count is a second, independent hardness measure.
 * usage: labeler in.txt out.csv threads SMAX SCOUNT
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static u64 G,NR,*R,P,*Q,*MASK,NG,*GQ; static uint8_t **GB; static int NW[64],OFF[64],ROWW;
static u64 *N; static long NN; static int NT; static u64 SMAX,SCOUNT;
typedef struct { int inR,k2; u64 kg; int sq; u64 smin,cnt; } lab; static lab *OUT;
static u64 gcd64(u64 a,u64 b){ while(b){ u64 t=a%b; a=b; b=t; } return a; }
static long findR(u64 r){ long lo=0,hi=(long)NR-1; while(lo<=hi){ long m=(lo+hi)/2; if(R[m]==r) return m; if(R[m]<r) lo=m+1; else hi=m-1; } return -1; }
static void label(u64 n,lab *o){
  long ri=findR(n%G); o->inR=ri>=0; o->k2=-1; o->kg=0;
  if(ri>=0) for(u64 i=0;i<P;i++){ u64 c=n%Q[i]; if((MASK[ri*ROWW+OFF[i]+(c>>6)]>>(c&63))&1){ o->k2=(int)i; break; } }
  for(u64 i=0;i<NG;i++) if(GB[i][n%GQ[i]]){ o->kg=GQ[i]; break; }
  u64 r=(u64)sqrtl((long double)n); while((u128)r*r>n) r--; while((u128)(r+1)*(r+1)<=n) r++; o->sq=(r*r==n);
  o->smin=0; o->cnt=0;
  for(u64 s=2;s<=SMAX;s++){ if(s>SCOUNT && o->smin) break;
    for(u64 A=1;2*A<=s;A++){ u64 B=s-A; if(gcd64(A,B)!=1) continue; u64 m=4*A*B; u64 E=m-(n%m);
      if(E<=s && s%E==0){ if(!o->smin) o->smin=s; if(s<=SCOUNT) o->cnt++; } } } }
static void *worker(void *a){ long id=(long)a; for(long i=id;i<NN;i+=NT) label(N[i],&OUT[i]); return 0; }
int main(int argc,char **argv){ if(argc<6) return 1; NT=atoi(argv[3]); SMAX=strtoull(argv[4],0,10); SCOUNT=strtoull(argv[5],0,10);
  FILE *f=fopen("tables/R.bin","rb"); fread(&G,8,1,f); fread(&NR,8,1,f); R=malloc(NR*8); fread(R,8,NR,f); fclose(f);
  f=fopen("tables/masks.bin","rb"); fread(&P,8,1,f); Q=malloc(P*8); fread(Q,8,P,f); ROWW=0; for(u64 i=0;i<P;i++){ NW[i]=(int)((Q[i]+63)/64); OFF[i]=ROWW; ROWW+=NW[i]; }
  MASK=malloc(NR*ROWW*8); fread(MASK,8,NR*ROWW,f); fclose(f);
  f=fopen("tables/generic.bin","rb"); fread(&NG,8,1,f); GQ=malloc(NG*8); GB=malloc(NG*sizeof(*GB)); for(u64 i=0;i<NG;i++){ fread(&GQ[i],8,1,f); GB[i]=malloc(GQ[i]); fread(GB[i],1,GQ[i],f); } fclose(f);
  long cap=1<<20; N=malloc(cap*8); NN=0; f=fopen(argv[1],"r"); unsigned long long v; while(fscanf(f,"%llu",&v)==1){ if(NN==cap){ cap*=2; N=realloc(N,cap*8); } N[NN++]=v; } fclose(f);
  OUT=calloc(NN,sizeof(lab)); pthread_t th[64]; for(long i=0;i<NT;i++) pthread_create(&th[i],0,worker,(void*)i); for(int i=0;i<NT;i++) pthread_join(th[i],0);
  f=fopen(argv[2],"w"); fprintf(f,"n,in_R,kill2,killg,is_square,smin,count\n");
  for(long i=0;i<NN;i++) fprintf(f,"%llu,%d,%d,%llu,%d,%llu,%llu\n",(unsigned long long)N[i],OUT[i].inR,OUT[i].k2,(unsigned long long)OUT[i].kg,OUT[i].sq,(unsigned long long)OUT[i].smin,(unsigned long long)OUT[i].cnt);
  fclose(f); return 0; }
