/* Restricted to primes 1081 mod 1560 below 10^9. Enumerate the smaller
   orientation with R=gcd(N,H), t=H/R. Output all hits on a final miss. */
#define main old_common
#include "common1638.c"
#undef main
static I gcd2(I a,I b){while(b){I u=a%b;a=b;b=u;}return a;}
static I kernel(I n){
    I k=1;
    for(I i=2;i*i<=n;i+=i==2?1:2){
        int parity=0;
        while(n%i==0){parity^=1;n/=i;}
        if(parity)k*=i;
    }
    return k*n;
}
static int search(I p,int verbose){
  I C=(p-1)*(p-2)/4;
  for(I R=1;R<=p/2;R++){
    I m=4*R,a=m-p%m,b=m-inverse(p,m),w=(a*b-1)/m;
    if(w>R)continue;
    for(int side=0;side<=1;side++){
      if(side && b%52!=19)continue;
      I stride=side?b:a;
      for(I t=w+(side?stride:0);t<=R;t+=stride){
        if(R%t)continue;
        I Q=side?b:b+m*((t-w)/a);
        if(Q%52!=19)continue;
        I f=side?a+m*((t-w)/b):a;
        if(f>=p || gcd2((p+f)/m,t)!=1)continue;
        assert((__int128)f*Q==1+(__int128)m*t && (p+f)%m==0);
        I s=kernel(R/t);
        if(verbose || C%s==0)printf("%lld %lld %lld %lld %lld %lld\n",(long long)p,(long long)f,(long long)Q,(long long)s,(long long)R,(long long)t);
        if(C%s==0)return 1;
      }
    }
  }
  return 0;
}
int main(void){
    long long p;
    while(scanf("%lld",&p)==1){
      assert(p%1560==1081 && p<1000000000 && p>0);
      if(!search(p,0)){printf("miss %lld\n",p);search(p,1);break;}
    }
    return 0;
}
