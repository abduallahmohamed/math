// Independent enumeration of index 1 and 2 using only small n or small a.
// For 3 <= p < 10^15. All products below fit uint64_t.
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
typedef uint64_t U;
static void test(U p,U h,U r,U s){
    if (r<=h || s<=h) return;
    if (h==1 ? (r%4!=2 || s%4!=2) :
        !((r%8==3 && s%8==5)||(r%8==5 && s%8==3))) return;
    U n=(r*s-1)/h;
    if(n<p && n>r && n>s && p%n==r)
        printf("%"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64"\n",h,n,r,s);
}
int main(int argc, char **argv){
    if(argc!=2)return 2;
    U p=strtoull(argv[1],NULL,10);
    if(p<3 || p>=1000000000000000ULL)return 2;
    U B=1;
    while(B*B*B<p) ++B;
    for(U n=3;n<=p/(B+1);n+=4){
        U r=p%n;
        if(r<2) continue;
        if(r%4==2 && n%8==3 && (n+1)%r==0)test(p,1,r,(n+1)/r);
        if((r%8==3||r%8==5) && (2*n+1)%r==0)test(p,2,r,(2*n+1)/r);
    }
    for(U a=1;a<=B;a++){
        U h=(a%2)?1:2;
        U M=h*p+a;
        for(U u=h+1;u*u<=M/a;u+=2){
            if(h==1?u%4!=2:(u%8!=3 && u%8!=5))continue;
            if((M-h*u)%(a*u)==0)test(p,h,u,(M-h*u)/(a*u));
            if(M%(a*u+h)==0 && M/(a*u+h)>u)test(p,h,M/(a*u+h),u);
        }
    }
}
