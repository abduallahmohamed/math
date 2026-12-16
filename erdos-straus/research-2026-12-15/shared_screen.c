/* Necessary size test for covering the Jacobi kernel at every odd shift 3 mod 4.
   Two consecutive integers (q-1)/2,(q+1)/2 are coprime. Their divisor counts
   for their squares multiply. Keep all prime factors here, regardless of sign. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#define H 4500000
static uint32_t tau[H+1];
int main(void) {
    for (int n=1;n<=H;n++) tau[n]=1;
    for (int l=2;l<=H;l++) if(tau[l]==1){
        for (int n=l;n<=H;n+=l){
            int u=n,e=0;
            do {u/=l;e++;} while(u%l==0);
            tau[n]*=2*e+1;
        }
    }
    for(int m=1;m<H;m+=2){
        int q=2*m+1;
        if(6ULL*tau[m]*tau[m+1]>=q) printf("%d\n",q);
    }
    return 0;
}
