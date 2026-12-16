/* hitcat: for every n in a list, count ALL family-1 template hits (A<=B, gcd=1, s=A+B<=SMAX, E|s, n=-E mod 4AB), split by category:
 * size bucket of the smaller parameter A (1 | 2 | 3-10 | 11-100 | >100)  x  parity of A*B (odd | even).  Output: 10 totals. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <pthread.h>
typedef uint64_t u64;
static u64 *N; static long NN; static int NT; static u64 SMAX; static u64 TOT[64][10];
static u64 gcd64(u64 a,u64 b){ while(b){ u64 t=a%b; a=b; b=t; } return a; }
static void *w(void *a){ long id=(long)a; u64 *t=TOT[id];
  for(long i=id;i<NN;i+=NT){ u64 n=N[i];
    for(u64 s=2;s<=SMAX;s++) for(u64 A=1;2*A<=s;A++){ u64 B=s-A; if(gcd64(A,B)!=1) continue; u64 m=4*A*B; u64 E=m-(n%m);
      if(E<=s && s%E==0){ int b=A==1?0:A==2?1:A<=10?2:A<=100?3:4; t[b*2+((A*B)%2==0)]++; } } } return 0; }
int main(int argc,char **argv){ NT=atoi(argv[2]); SMAX=strtoull(argv[3],0,10); long cap=1<<20; N=malloc(cap*8); NN=0; FILE *f=fopen(argv[1],"r"); unsigned long long v;
  while(fscanf(f,"%llu",&v)==1){ if(NN==cap){ cap*=2; N=realloc(N,cap*8); } N[NN++]=v; } fclose(f);
  pthread_t th[64]; for(long i=0;i<NT;i++) pthread_create(&th[i],0,w,(void*)i); for(int i=0;i<NT;i++) pthread_join(th[i],0);
  for(int c=0;c<10;c++){ u64 x=0; for(int i=0;i<NT;i++) x+=TOT[i][c]; printf("%llu%s",(unsigned long long)x,c<9?" ":"\n"); } return 0; }
