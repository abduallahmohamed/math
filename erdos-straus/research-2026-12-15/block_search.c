/* Ordered candidates in the eleven starts with 503*919 dividing p+8. */
#define main pattern_main
#include "pattern_exact.c"
#undef main
int main(void){
 for(int q=3;q<=19;q+=4)for(int x=1;x<q;x++)for(int y=1;y<q;y++)if(x*y%q==1)inv[q][x]=y;
 U a[11],m=82162080ULL*503*919;
 for(int j=0;j<11;j++){
   int ok=scanf("%" SCNu64,&a[j]);assert(ok==1&&a[j]<m&&(a[j]+8)%(503*919)==0);
 }
 for(U k=0;k<=29521;k++)for(int j=0;j<11;j++){
   U p=a[j]+k*m;
   assert((W)19*p+1<(W)4*UINT64_MAX);
   if(!prime(p))continue;
   int q=3;
   for(;q<=19;q+=4)if(hit(p,q,1)||hit(p,q,2))break;
   if(q==23){printf("%" PRIu64 "\n",p);fflush(stdout);if(p==1121232619802287441ULL)return 0;}
 }
 return 0;
}
