#include <stdio.h>
#include <inttypes.h>
#include <assert.h>
#include <stdlib.h>
int main(int argc,char **argv){
    assert(argc==3);
    uint64_t p=strtoull(argv[1],NULL,10), start=strtoull(argv[2],NULL,10), n=0;
    assert(p>1 && p<3000000000000ULL && start>=1 && start<=100000);
    // j < 1,225,000, and p*(j+1)+j+1 < 4e18.
    for(uint64_t j=start;4*j*(j+1)<2*p;j++){
        uint64_t d=4*j*(j+1), a=p*j+j+1, b=p*(j+1)+j;
        for(uint64_t f=d-p%d;f<p;f+=d){
            ++n;
            if(a%f==0 || b%f==0){
                printf("hit %" PRIu64 " %" PRIu64 "\n",j,f);return 0;
            }
        }
    }
    printf("empty %" PRIu64 "\n",n);
}
