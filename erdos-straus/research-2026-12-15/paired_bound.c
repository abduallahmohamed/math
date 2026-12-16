/* Seek a five-miss prime where the square through sqrt(p) is empty. */
#define main other_main
#include "pattern_exact.c"
#undef main
static U pf[64], mult[64],D,limit;
static int npr;
static U witness(int j,U h){
 if(j==npr)return (52*h+1)%D?0:h;
 for(U i=0;i<=2*mult[j];i++){
   U z=witness(j+1,h);
   if(z)return z;
   if(h>limit/pf[j])break;
   h*=pf[j];
 }
 return 0;
}
static int compare_U(const void *a,const void *b){
 U x=*(const U*)a,y=*(const U*)b;
 return (x>y)-(x<y);
}
static U least(U p,U R,U *dd,U *qq){
 U best=R+1;

 for(D=71;D<best;D+=52){
   U u=(p+D)/52;
   limit=((best-1)*D-1)/52;
   nf=0;
   for(U r=2;r<=71;r++)while(u%r==0){arr[nf++]=r;u/=r;}
   factor(u);
   qsort(arr,nf,sizeof(U),compare_U);npr=0;
   for(int j=0;j<nf;j++){
     if(!j||arr[j]!=arr[j-1]){pf[npr]=arr[j];mult[npr++]=0;}
     mult[npr-1]++;
   }
   U h=witness(0,1);
   if(h) {
      U Q=(52*h+1)/D;
      assert(Q>=63&&Q<=R&&Q%52==11&&mul((p+D)/52,(p+D)/52,h)==0);
      U value=D>Q?D:Q;
      *dd=D;*qq=Q;best=value;
      while(Q>D){
         limit=(D*(Q-1)-1)/52;
         h=witness(0,1);
         if(!h)break;
         Q=(52*h+1)/D;
         best=D>Q?D:Q;
         *qq=Q;
      }
   }
 }
 return best;
}
int main(int argc,char **argv){
 assert(argc==2);
 U cap=strtoull(argv[1],0,10);
 assert(cap<=10000000);
 for(int q=3;q<=19;q+=4)for(int x=1;x<q;x++)for(int y=1;y<q;y++)if(x*y%q==1)inv[q][x]=y;
 U starts[11];
 for(int a=0;a<11;a++)assert(scanf("%" SCNu64,&starts[a])==1&&starts[a]<82162080);
 int cases=0;
 for(U k=0;k<cap;k++)for(int a=0;a<11;a++){
   U p=starts[a]+k*82162080;
   if(!prime(p))continue;
   int q=3;
   for(;q<=19;q+=4)if(hit(p,q,1)||hit(p,q,2))break;
   if(q<=19)continue;
   cases++;
   U hi=1,lo=0;
   while(hi*hi<=p)hi*=2;
   while(hi>lo+1){U mid=(hi+lo)/2;if(mid*mid<=p)lo=mid;else hi=mid;}
   U d=0,b=0,v=least(p,lo,&d,&b);
   printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",p,lo,d,b,v);
   fflush(stdout);
   if(v>lo)return 0;
 }
}
