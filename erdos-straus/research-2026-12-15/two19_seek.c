// Candidate generator only. Replay the witness in two19_check.py.
#define main old_main
#include "pattern_exact.c"
#undef main
static int divides_target(U n,U q){
 nf=0;factor(n);
 U mask=2;
 for(int j=0;j<nf;j++)for(int z=0;z<2;z++){
   U a=mask;
   while(a){U x=__builtin_ctzll(a);a&=a-1;mask|=1ULL<<((x*(arr[j]%q))%q);}
 }
 return (mask>>((3*q-1)/4))&1; // q=3 mod4 => -1/4 = (3q-1)/4
}
static U core(U m,U r){
 for(U j=2;j<40 && m>=j*r;j++)while(m%j==0)m/=j;
 return m>=r && prime(m)?m:0;
}
int main(){
 U ct=0;
 for(U p=1201;p<30000000000ULL;p+=120){
   int c;
   switch(p%19){case 13:c=4;break;case 10:c=9;break;case 3:c=11;break;case 12:c=17;break;default:continue;}
   U r=(p+19)/20;
   if(power(p,3,7)!=1||power(p,5,11)!=1)continue;
   U m=(p*c+5)/19;
   if(!core(m,r)||!core(m+p,r)||!prime(r)||!prime(p))continue;
   ct++;
   int q=3;
   for(;q<=19;q+=4)if(divides_target((p+q)/4,q)||divides_target((p*q+1)/4,q))break;
   if(q>19){printf("p=%llu r=%llu c=%d m=%llu a=%llu b=%llu tested=%llu\n",(long long)p,(long long)r,c,(long long)m,(long long)(m/core(m,r)),(long long)((m+p)/core(m+p,r)),(long long)ct);return 0;}
 }
 printf("no candidate count %llu\n",(long long)ct);
}
