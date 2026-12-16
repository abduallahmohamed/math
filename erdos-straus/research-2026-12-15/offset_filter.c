/* Pre-screen the small fixed sums for an obstruction. Every returned result is verified in Python. */
#include <stdio.h>
#include <stdint.h>
static unsigned char composite[1001];
static uint32_t powr(uint64_t a,unsigned n,unsigned p){
    uint64_t r=1;
    while(n){
        if(n&1)r=r*a%p;
        a=a*a%p;n>>=1;
    }
    return r;
}
static int possible(unsigned n){
    unsigned d=n-1;
    while(!(d&1))d>>=1;
    uint64_t r=powr(2,d,n);
    if(r==1)return 1;
    while(d<n-1){
        if(r==n-1)return 1;
        r=r*r%n; d*=2;
    }
    return 0;
}
int main(void){
    for(int i=2;i<=1000;i++)if(!composite[i])for(int j=i*i;j<=1000;j+=i)composite[j]=1;
    for(unsigned L=152*24*24*24*24+1; L<152*24*24*24*24+30000000; L+=2){
        unsigned p=24*L+1;
        if(!(L%3))continue;
        int ok=1;
        for(unsigned r=5;r<=1000;r+=2)if(!composite[r]){
            unsigned v=p%r;
            if(!(L%r)||!v || (r%4==3 && v==r-1) ||
               ((r%8==5||r%8==7) && (v==r-2 || 2*v+1==r)) ||
               (r%3==2 && (v==r-3 || (3*v+1)%r==0))){ok=0;break;}
        }
        if(ok && possible(L) && possible(p))printf("%u\n",L);
    }
}
