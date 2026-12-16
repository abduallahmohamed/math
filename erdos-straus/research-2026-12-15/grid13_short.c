#include <stdio.h>
#include <stdint.h>
#include <assert.h>
typedef int64_t I;
int main(void){
 long long input;
 while(scanf("%lld",&input)==1){
  I p=input;
  assert(p>0 && p<1000000000 && p%1560==1081);
  int found=0;
  for(I m=1;m*m<=p && !found;m++){
   I top=(19*p+1)/(988*m-676);
   for(I k=p/(52*m)+1;k<=top;k++){
    I f=52*m*k-p;
    if((676*k+1)%f)continue;
    I Q=(676*k+1)/f;
    assert(Q%52==19 && (13*p+m)%f==0);
    printf("%lld %lld %lld %lld %lld\n",input,(long long)m,(long long)k,(long long)f,(long long)Q);
    found=1;break;
   }
  }
  if(!found){printf("miss %lld\n",input);break;}
 }
}
