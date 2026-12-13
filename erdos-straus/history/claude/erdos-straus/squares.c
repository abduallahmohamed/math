/* squares: close the perfect-square case inside the project.
 * A candidate n = s^2 is solved by scaling a decomposition of 4/s by s.  This tool finds, for EVERY s in [slo, shi] coprime to 6,
 * a family-1 certificate (A,B,E): E | A+B, 4AB | s+E, D=(s+E)/(4AB), C=(A+B)/E, and checks the identity 4ABCD = A + B + sC
 * in 128-bit integer arithmetic (which gives 4/s = 1/(sBCD) + 1/(sACD) + 1/(ABD)).
 * Prints totals, the largest A+B needed, and every SAMPLE-th certificate for an independent exact re-check.
 * usage: squares slo shi threads sample_step out_file */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <pthread.h>
#include <math.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static u64 SLO,SHI,STEP; static int NT; static FILE *out; static pthread_mutex_t mu=PTHREAD_MUTEX_INITIALIZER;
static u64 g_n=0,g_fail=0,g_max=0,g_maxs=0,g_root=0;
static u64 gcd64(u64 a,u64 b){ while(b){ u64 t=a%b; a=b; b=t; } return a; }
static void *w(void *arg){ long id=(long)arg; u64 cnt=0,fail=0,mx=0,mxs=0,nroot=0;
  u64 span=(SHI-SLO)/NT+1, a=SLO+span*id, b=a+span-1; if(b>SHI) b=SHI;
  for(u64 s0=a;s0<=b;s0++){ if(s0%2==0||s0%3==0) continue; int ok=0;
    u64 s=s0; for(;;){ u64 r=(u64)sqrtl((long double)s); while(r*r>s) r--; while((r+1)*(r+1)<=s) r++; if(r*r==s && r>1) s=r; else break; }   /* a square can never be solved by a residue identity: descend to its root */
    if(s!=s0) nroot++;
    for(u64 t=2;t<=60000&&!ok;t++) for(u64 A=1;2*A<=t;A++){ u64 B=t-A; if(gcd64(A,B)!=1) continue; u64 m=4*A*B; u64 E=m-(s%m);
        if(E<=t && t%E==0){ u64 D=(s+E)/m, C=t/E;
          if((u128)4*A*B*C*D==(u128)A+B+(u128)s*C){ ok=1; if(t>mx){ mx=t; mxs=s; }
            if(s0%STEP==1||s!=s0){ pthread_mutex_lock(&mu); fprintf(out,"%llu %llu %llu %llu %llu\n",(unsigned long long)s0,(unsigned long long)s,(unsigned long long)A,(unsigned long long)B,(unsigned long long)E); pthread_mutex_unlock(&mu); } }
          break; } }
    cnt++; if(!ok){ fail++; pthread_mutex_lock(&mu); fprintf(out,"FAIL %llu\n",(unsigned long long)s0); pthread_mutex_unlock(&mu); } }
  pthread_mutex_lock(&mu); g_n+=cnt; g_fail+=fail; g_root+=nroot; if(mx>g_max){ g_max=mx; g_maxs=mxs; } pthread_mutex_unlock(&mu); return 0; }
int main(int argc,char **argv){ if(argc<6) return 1; SLO=strtoull(argv[1],0,10); SHI=strtoull(argv[2],0,10); NT=atoi(argv[3]); STEP=strtoull(argv[4],0,10); out=fopen(argv[5],"w"); if(!out) return 2;
  pthread_t th[64]; for(long i=0;i<NT;i++) pthread_create(&th[i],0,w,(void*)i); for(int i=0;i<NT;i++) pthread_join(th[i],0); fclose(out);
  printf("{\"slo\":%llu,\"shi\":%llu,\"s_coprime_to_6\":%llu,\"s_that_are_squares_descended\":%llu,\"failures\":%llu,\"max_depth\":%llu,\"at_s\":%llu}\n",(unsigned long long)SLO,(unsigned long long)SHI,(unsigned long long)g_n,(unsigned long long)g_root,(unsigned long long)g_fail,(unsigned long long)g_max,(unsigned long long)g_maxs); return 0; }
