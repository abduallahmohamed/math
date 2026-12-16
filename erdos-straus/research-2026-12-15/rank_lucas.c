/* GCD of the modulus with the Lucas term U_e(h) and with T_e(h)-1.
   Input lines in hex: h, e, modulus.  Output in hex.
   U_0=0, U_1=1, T_0=1, T_1=h, both with recurrence X'=2hX-Xprev.
   U_2m=2 U_m(U_{m+1}-h U_m), U_{2m+1}=U_{m+1}^2-U_m^2. */
#include <gmp.h>
#include <stdio.h>
#include <assert.h>
int main(void){
  mpz_t h,e,m,a,b,c,d,s,t;
  mpz_inits(h,e,m,a,b,c,d,s,t,NULL);
  while(gmp_scanf("%Zx%Zx%Zx",h,e,m)==3){
    assert(mpz_sgn(m)>0 && mpz_sgn(e)>0);
    mpz_set_ui(a,0);mpz_set_ui(b,1);
    for(size_t i=mpz_sizeinbase(e,2); i-->0; ){
      mpz_sub(s,b,a);mpz_add(t,b,a);
      mpz_mul(d,s,t);mpz_mod(d,d,m);
      mpz_mul(s,h,a);mpz_sub(s,b,s);mpz_mul(c,s,a);
      mpz_mul_2exp(c,c,1);mpz_mod(c,c,m);
      if(mpz_tstbit(e,i)){
        mpz_mul(s,h,d);mpz_mul_2exp(s,s,1);
        mpz_sub(s,s,c);mpz_mod(b,s,m);mpz_set(a,d);
      }else{mpz_set(a,c);mpz_set(b,d);}
    }
    mpz_mul(s,h,a);mpz_sub(s,b,s);mpz_sub_ui(s,s,1);
    mpz_gcd(c,a,m);mpz_gcd(d,s,m);
    gmp_printf("%Zx %Zx\n",c,d);fflush(stdout);
  }
  mpz_clears(h,e,m,a,b,c,d,s,t,NULL);return 0;
}
