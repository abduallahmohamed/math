/* Check both possible square roots for each z=C^2 D above a dual cutoff. */
#define main other_main
#include "pattern_exact.c"
#undef main

static U root(U a,U r,U odd,int s,U non) {
 if(!a)return 0;
 U x=power(a,(odd+1)/2,r);
 U b=mul(power(a,odd-1,r),a,r);
 while(b!=1){
    int i=0;U u=b;
    while(u!=1 && i<s){u=mul(u,u,r);i++;}
    if(i>=s){assert(power(a,(r-1)/2,r)==r-1);return r;}
    U y=non;
    for(int j=0;j<s-i-1;j++)y=mul(y,y,r);
    x=mul(x,y,r);non=mul(y,y,r);b=mul(b,non,r);s=i;
 }
 assert(mul(x,x,r)==a);
 return x;
}
int main(int argc,char **argv){
 assert(argc==4);
 U p=strtoull(argv[1],0,10),r=strtoull(argv[2],0,10),K=strtoull(argv[3],0,10);
 assert(prime(r)&&r>2&&p>K&&K>=2&&p<((U)1<<41)&&r<((U)1<<41));
 int s=__builtin_ctzll(r-1);U odd=(r-1)>>s;
 U non=2;
 while(power(non,(r-1)/2,r)!=r-1)non++;
 non=power(non,odd,r);
 W wide=(W)(p+K)*(p+K)/(4*((W)r*K-1));
 assert(wide<((W)1<<45));
 U cap=(U)wide,roots=0,trials=0,hits=0;
 for(U z=1;z<=cap;z++){
   U x=root((r-4*z%r)%r,r,odd,s,non);
   if(x==r)continue;
   for(int u=0;u<(x?2:1);u++){
     roots++;
     U d0=((u?r-x:x)+r-p%r)%r;
     for(U d=d0;d<=p;d+=r){
       if(d<=K||d%4!=3)continue;
       trials++;
       W V=(W)p*p+4*z;
       if(V%d)continue;
       W num=(W)(p+d)*(p+d)+4*z,den=(W)4*z*d;
       if(num%den||num/den%r)continue;
       printf("candidate d,z %" PRIu64 " %" PRIu64 "\n",d,z);hits++;
     }
   }
 }
 printf("cap roots trials candidates %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",cap,roots,trials,hits);
}
