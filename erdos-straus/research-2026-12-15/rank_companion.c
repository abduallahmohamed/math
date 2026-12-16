/* Independent first-coordinate calculation. Return gcd(H_e^2-1,m).
   H_0=1, H_1=h, H_{2j+1}=2H_j H_{j+1}-h, H_{2j}=2H_j^2-1. */
#include <gmp.h>
#include <assert.h>
#include <stdio.h>
int main(void) {
  mpz_t h,e,m,a,b,u,v;
  mpz_inits(h,e,m,a,b,u,v,NULL);
  while(gmp_scanf("%Zx%Zx%Zx",h,e,m)==3) {
    assert(mpz_sgn(m)>0 && mpz_sgn(e)>0);
    mpz_set_ui(a,1);
    mpz_set(b,h);
    for(size_t i=mpz_sizeinbase(e,2);i-->0;) {
      int bit=mpz_tstbit(e,i);
      mpz_mul(u,a,b);
      mpz_mul_2exp(u,u,1);mpz_sub(u,u,h);
      if(bit) mpz_mul(v,b,b);else mpz_mul(v,a,a);
      mpz_mul_2exp(v,v,1);mpz_sub_ui(v,v,1);
      if(bit){mpz_mod(a,u,m);mpz_mod(b,v,m);}
      else {mpz_mod(b,u,m);mpz_mod(a,v,m);}
    }
    mpz_mul(u,a,a);mpz_sub_ui(u,u,1);
    mpz_gcd(v,u,m);gmp_printf("%Zx\n",v);fflush(stdout);
  }
  mpz_clears(h,e,m,a,b,u,v,NULL);return 0;
}
