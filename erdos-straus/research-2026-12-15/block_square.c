/* Enumerate every hit inside the square for one certified input. */
#define main pattern_main
#include "pattern_exact.c"
#undef main
static U primes[64],mult[64],s,p;
static int count;
static void walk(int i,U h,U cap,U d){
 if(i==count){
   U a=52*h+1;
   if(a%d==0)printf("%" PRIu64 " %" PRIu64 "\n",d,a/d);
   return;
 }
 for(U e=0;e<=2*mult[i];e++){
   walk(i+1,h,cap,d);
   if(h>cap/primes[i])break;
   h*=primes[i];
 }
}
int main(void){
 if(scanf("%" SCNu64 " %" SCNu64,&p,&s)!=2)return 1;
 assert(p<10000000000000000ULL&&s<100000000&&s*s<=p&&(s+1)*(s+1)>p);
 for(U d=19;d<=s;d+=52){
   assert((p+d)%52==0);
   U u=(p+d)/52,n=u;
   nf=0;
   for(U r=2;r<=100;r++)while(n%r==0){arr[nf++]=r;n/=r;}
   factor(n);count=0;
   for(int i=0;i<nf;i++){
     U r=arr[i];int j=0;while(j<count&&primes[j]!=r)j++;
     if(j==count){primes[count]=r;mult[count++]=0;assert(prime(r));}
     mult[j]++;assert(u%r==0);u/=r;
   }
   assert(u==1);
   walk(0,1,(d*s-1)/52,d);
 }
 return 0;
}
