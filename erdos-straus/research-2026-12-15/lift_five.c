/* Search only the candidate z=5 or z=6 progressions. Stop at the first five-miss prime. */
#define main other_main
#include "pattern_exact.c"
#undef main
int main(int argc,char **argv){
 assert(argc==1||(argc==2&&argv[1][0]=='6'));
 U d=argc==1?2359:71,n=argc==1?2930:234,Q=argc==1?189239:40103;
 for(int q=3;q<=19;q+=4)for(int x=1;x<q;x++)for(int y=1;y<q;y++)if(x*y%q==1)inv[q][x]=y;
 U start[11],step;
 assert(scanf("%" SCNu64,&step)==1&&step<100000000000);
 int count=0;
 while(count<11 && scanf("%" SCNu64,&start[count])==1)count++;
 for(U k=0;k<100000;k++)for(int j=0;j<count;j++){
   U p=start[j]+k*step;
   assert((p+d)%(52*n)==0);
   if(p<Q*Q||!prime(p))continue;
   U C=(p+d)/(52*n);
   if(argc==1?gcd(n,C)!=1:!prime(C))continue;
   int q=3;
   for(;q<=19;q+=4)if(hit(p,q,1)||hit(p,q,2))break;
   if(q<=19)continue;
   printf("%" PRIu64 " %" PRIu64 " %d\n",p,k,j);
   return 0;
 }
 return 1;
}
