/* Direct check for H=169k and N=13mk with m,k positive. Also check
   H|N independently. Neither loop assumes the smaller orientation. */
#include <stdint.h>
#include <stdio.h>
#include <assert.h>
typedef int64_t I;
int main(void){
    long long input;
    while(scanf("%lld",&input)==1){
        I p=input;
        assert(p%1560==1081 && p>0 && p<1000000000);
        int hits=0;
        for(I j=0;j<=1;j++){
            I d=j?1:169,z=j?4:52,bound=(19*p+1)/(19*z-4*d);
            I k=1;
            for(;k<=bound;k++){
                I f=z*k-p%(z*k),v=4*d*k+1;
                if(v<19*f || v%f)continue;
                I Q=v/f;
                if(Q%52!=19)continue;
                assert((p+f)%(z*k)==0 && f*Q==v);
                hits++;
                printf("%lld %lld hit %lld %lld %lld\n",input,(long long)d,(long long)k,(long long)f,(long long)Q);
                break;
            }
            if(k>bound)printf("%lld %lld exhausted %lld\n",input,(long long)d,(long long)bound);
        }
        if(!hits)break;
    }
}
