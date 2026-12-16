/* Bulk integer factorization. Reuse the existing local 64-bit routines. */
#define main other_main
#include "pattern_exact.c"
#undef main
int main(void){
 U n;
 while(scanf("%" SCNu64,&n)==1){
   assert(n);
   nf=0;
   for(U r=2;r<=71;r++)while(n%r==0){arr[nf++]=r;n/=r;}
   factor(n);
   for(int i=0;i<nf;i++)printf("%" PRIu64 " ",arr[i]);
   puts("");
 }
 return 0;
}
