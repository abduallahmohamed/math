/* Find candidates for an isolated divisor-substitution graph at p=480x+1.
   The proof uses the exact Python certificate, never the filter by itself. */
#define main unrelated_main
#include "pattern_exact.c"
#undef main
#define BLOCK 65536
#define CUT 2000
static unsigned char out[BLOCK];
static unsigned chunk[CUT*24],offset[CUT*24],count;
static const U coeff[]={480,160,320,120,240,360,96,384,300,420};
int main(int argc,char **argv){
 assert(argc==3);
 U lo=strtoull(argv[1],NULL,10),hi=strtoull(argv[2],NULL,10);
 assert(100000000<=lo && lo<=hi && hi<1000000000000ULL);
 /* Direct checks modulo 7 and 11 leave only x=0 or 63 mod 77. */
 for(unsigned shift=0;shift<=63;shift+=63){
 count=0;
 for(unsigned l=13;l<CUT;l++){
    if(!prime(l))continue;
    for(unsigned i=0;i<l;i++){
        U v=(77*i+shift)%l;
        int banned=0;
        for(int j=0;j<(l%4==3?10:6);j++)if((coeff[j]*v+1)%l==0)banned=1;
        if(l%4==3)for(U a=120;a<=360;a+=120)
            if(((480*v+1)*(a*v+1)+1)%l==0)banned=1;
        if(banned){chunk[count]=l;offset[count++]=i;}
    }
 }
 U first=(lo-shift+76)/77,last=(hi-shift+76)/77;
 for(U start=first;start<last;start+=BLOCK){
    unsigned n=last-start>BLOCK?BLOCK:(unsigned)(last-start);
    for(unsigned i=0;i<n;i++)out[i]=0;
    for(unsigned j=0;j<count;j++){
        unsigned l=chunk[j],k=(offset[j]+l-start%l)%l;
        for(;k<n;k+=l)out[k]=1;
    }
    for(unsigned i=0;i<n;i++)if(!out[i]){
        U x=77*(start+i)+shift;int j=0;
        for(;j<6;j++)if(!prime(coeff[j]*x+1))break;
        if(j==6){printf("%" PRIu64 "\n",x);fflush(stdout);}
    }
 }
}
}
