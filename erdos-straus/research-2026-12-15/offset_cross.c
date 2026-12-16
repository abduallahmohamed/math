/* Independent direct progression check. No reciprocal residues or character sieve in the tail except the global s lower bound. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char **argv) {
    assert(argc==4);
    uint64_t p=strtoull(argv[1],NULL,10), d=atoi(argv[2]), start=atoi(argv[3]);
    assert(p<5200000000000ULL && d>=1 && d<=2 && start>=1 && start<500000);
    uint64_t n=0;
    for (uint64_t j=start;22*j*(j+d)<p;j++){
        if(d==2 && j%2==0)continue;
        /* j<487000 and p*(j+2)+j+2<2.54e18. */
        uint64_t a=p*j+(j+d),b=p*(j+d)+j,W=4*j*(j+d);
        for(uint64_t f=W-p%W; f<p; f+=W){
            ++n;
            if(!(a%f) || !(b%f)) {
                printf("hit %llu %llu\n",(unsigned long long)j,(unsigned long long)f);
                return 0;
            }
        }
    }
    printf("empty %llu\n",(unsigned long long)n);
}
