/* Restrict to H=13N/m with 13m|N. Then H is divisible by 169,
   t=H/gcd(N,H) divides 13. See checkpoint for the swap argument. */
#define main old_common
#include "common1638.c"
#undef main
static int scan_m(I p){
  for(I R=13;R<=p/2;R+=13){
    I z=4*R,a=z-p%z,b=z-inverse(p,z),w=(a*b-1)/z;
    if(w>13)continue;
    for(I t=1;t<=13;t+=12){
      if(w>t || R*t%169)continue;
      for(int side=0;side<=1;side++){
        I stride=side?b:a;
        if((t-w)%stride || (side && w==t))continue;
        I Q=side?b:b+z*((t-w)/a);
        I f=side?a+z*((t-w)/b):a;
        if(Q%52!=19 || f>=p)continue;
        assert((p+f)%z==0 && (__int128)f*Q==1+(__int128)z*t);
        I m=13*((p+f)/z)/t;
        assert((p+f)%(52*m)==0 && (13*p+m)%f==0);
        printf("%lld %lld %lld %lld\n",(long long)p,(long long)m,(long long)f,(long long)Q);
        return 1;
      }
    }
  }
  return 0;
}
int main(void){
    long long p;
    while(scanf("%lld",&p)==1){
      assert(p%1560==1081 && p<1000000000 && p>0);
      if(!scan_m(p)){printf("miss %lld\n",p);break;}
    }
    return 0;
}
