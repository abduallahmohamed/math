/* Factorization helper. The caller certifies all prime factors and products.
   Requires a 64-bit unsigned long and GMP. */
#define main old_main
#include "pattern_exact.c"
#undef main
#include <gmp.h>
#include <limits.h>
_Static_assert(ULONG_MAX==UINT64_MAX,"64-bit unsigned long needed");
static void advance(mpz_t x, unsigned long c, const mpz_t n){
    mpz_mul(x,x,x); mpz_add_ui(x,x,c); mpz_mod(x,x,n);
}
static void split(const mpz_t n){
    if(mpz_fits_ulong_p(n)){
        nf=0;factor(mpz_get_ui(n));
        for(int i=0;i<nf;i++)printf("%" PRIu64 " ",arr[i]);
        return;
    }
    if(mpz_probab_prime_p(n,20)){gmp_printf("%Zd ",n);return;}
    mpz_t x,y,z,g,t;
    mpz_inits(x,y,z,g,t,NULL);
    for(unsigned long c=1;;c++){
        mpz_set_ui(x,2);mpz_set_ui(y,2);mpz_set_ui(z,1);
        for(int j=0;j<50000;j++){
            for(int k=0;k<64;k++){
                advance(x,c,n);advance(y,c,n);advance(y,c,n);
                mpz_sub(t,x,y);mpz_mul(z,z,t);mpz_mod(z,z,n);
            }
            mpz_gcd(g,z,n);
            if(mpz_cmp_ui(g,1)>0)break;
        }
        if(mpz_cmp_ui(g,1)>0 && mpz_cmp(g,n)<0)break;
    }
    mpz_divexact(t,n,g);split(g);split(t);
    mpz_clears(x,y,z,g,t,NULL);
}
int main(void){
    mpz_t n;mpz_init(n);
    while(gmp_scanf("%Zd",n)==1){
        assert(mpz_sgn(n)>0);
        for(unsigned long l=2;l<=103;l++)
            while(mpz_divisible_ui_p(n,l)){printf("%lu ",l);mpz_divexact_ui(n,n,l);}
        split(n);puts("");
    }
    mpz_clear(n);return 0;
}
