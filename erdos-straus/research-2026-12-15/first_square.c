/* Stop at one full five-shift miss with a prescribed square root at d=71. */
#define main other_main
#include "pattern_exact.c"
#undef main
int main(void){
 for(int q=3;q<=19;q+=4)for(int x=1;x<q;x++)for(int y=1;y<q;y++)if(x*y%q==1)inv[q][x]=y;
 U start[32];int n=0;
 while(n<32 && scanf("%" SCNu64,&start[n])==1)n++;
 assert(n==22);
 const U step=4324320ULL*19*71;
 for(U k=0;k<100000;k++)for(int j=0;j<n;j++){
   U p=start[j]+k*step;
   assert(start[j]<step && (p+71)%52==0);
   U u=(p+71)/52;
   assert(mul(u,u,71)==15);
   if(!prime(p))continue;
   int q=3;
   for(;q<=19;q+=4)if(hit(p,q,1)||hit(p,q,2))break;
   if(q<=19)continue;
   nf=0;factor(u);
   /* A divisor >1 of u^2 with residue 1 would lower h below u^2. */
   int s[71]={0};
   for(int i=0;i<2*nf;i++){
     int r=arr[i%nf]%71;
     int a[71]={0};a[r]=1;
     for(int b=1;b<71;b++)if(s[b])a[b*r%71]=1;
     for(int b=1;b<71;b++)s[b]|=a[b];
   }
   if(!s[1]){printf("%" PRIu64 " %" PRIu64 " %d\n",p,k,j);return 0;}
 }
 return 1;
}
