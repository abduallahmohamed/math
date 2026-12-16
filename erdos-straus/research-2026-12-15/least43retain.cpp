#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <cassert>
using N=long long;
constexpr N D=2231;
int main(int argc,char**argv){
 assert(argc==2);
 N b=std::atoll(argv[1]);
 assert(1<=b&&b<=100);
 for(N v=1;v*4<D;v++){
    N t=b*v;
    for(N g=1;g*g<=t;g++)if(t%g==0){
        N fac[2]={g,t/g};
        for(int i=0;i<1+(fac[0]!=fac[1]);i++){
            N w=4*t*t/fac[i]+1;
            for(N k=1;k*4*v<D;k++){
                N f=D-4*k*v;
                if(w%f==0 && std::gcd(k,b)==1)std::printf("%lld %lld %lld %lld %lld\n",v,fac[i],-k,f,w/f);
            }
        }
    }
 }
 N B=b*b*D;
 for(N k=1;4*k<B;k++)if(std::gcd(k,b)==1){
    for(N g=1;4*g*k<B;g++){
        for(N u=1;4*g*k*u<B;u++){
           N m=B-4*g*k*u;
           N r=g*(D*u+k);
           if(r%m!=0)continue;
           N v=r/m;
           if(b*v%g!=0||(4*v*u+1)%D!=0)continue;
           N Q=(4*v*u+1)/D,f=D+4*k*v;
           assert(Q%4==3 && (__int128)f*Q==(__int128)4*b*v*b*v/g+1);
           std::printf("%lld %lld %lld %lld %lld\n",v,g,k,f,Q);
        }
    }
 }
}
