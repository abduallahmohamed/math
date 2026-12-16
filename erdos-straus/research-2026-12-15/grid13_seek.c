/* Falsification only, using exhaustive normalized exit enumeration on any final miss.
 * Restrict p<1e9. */
#include <stdlib.h>
#define main old_common
#include "common1638.c"
#undef main
static int full(I p,I lo,I hi){
 for(I R=lo;R<=hi;R++){
  I m=4*R,a=m-p%m,b=m-inverse(p,m),w=(a*b-1)/m;
  if(w>R) continue;
  for(int s=0;s<=1;s++){
   if(s&&b%52!=19)continue;
   I stride=s?b:a;
   for(I t=w+(s?stride:0);t<=R;t+=stride){
    if(R%t)continue;
    I Q=s?b:b+m*((t-w)/a);
    if(Q%52!=19)continue;
    I f=s?a+m*((t-w)/b):a;
    if(f>=p)continue;
    assert((__int128)f*Q==1+(__int128)m*t && (p+f)%m==0);
    printf("%lld %lld %lld\n",(long long)p,(long long)f,(long long)Q);
    return 1;
   }
  }
 }
 return 0;
}
int main(void){
 long long input;
 while(scanf("%lld",&input)==1){
  I p=input;
  assert(p>=1081 && p<1000000000 && p%1560==1081);
  if(!full(p,1,p/2)){printf("failure %lld\n",input);return 1;}
 }
 return 0;
}
