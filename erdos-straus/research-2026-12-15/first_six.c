/* Target a local control, no claim of minimality. */
#define main previous_pattern_main
#include "pattern_exact.c"
#undef main
static int filter(U p,int m,int require){
    for(int i=0;i<2;++i){
        U n=i?p*m+1:p+m;
        nf=0;
        for(U j=2;j<=120;j++)while(n%j==0){arr[nf++]=j;n/=j;}
        factor(n);
        int allone=1,allpos=1;
        for(int j=0;j<nf;++j){
            if(arr[j]%6!=1)allone=0;
            if(power(arr[j],(p-1)/2,p)!=1)allpos=0;
        }
        if(!allpos && !(m==6&&allone))return 0;
        if(!allpos)require=0;
    }
    return !require;
}
int main(void){
    for(U p=241;p<=32771281;p+=120){
        if(!prime(p))continue;
        int ok=1;
        for(int m=1;m<=8&&ok;m++)ok=filter(p,m,m==6);
        if(ok){printf("%" PRIu64 "\n",p);fflush(stdout);}
    }
    return 0;
}
