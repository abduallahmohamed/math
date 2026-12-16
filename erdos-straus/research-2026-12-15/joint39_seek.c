#define main old_main
#include "pattern_exact.c"
#undef main
static U step39(U S,int q,int r){
 U m=S;
 while(m){int x=__builtin_ctzll(m);m&=m-1;S|=1ULL<<(x*r%q);S|=1ULL<<(x*inv[q][r]%q);}
 return S;
}
static int ok(U p,int q,int s){
 U n=(s?p*q+1:p+q)/4,T=1ULL<<(q-(s?1:p%q)),S=2;
 for(int v=2;v<=53;v++)while(n%v==0){S=step39(S,q,v%q);if(S&T)return 0;n/=v;}
 if(step39(S,q,n%q)&T)return 0;
 nf=0;factor(n);
 for(int i=0;i<nf;i++){S=step39(S,q,arr[i]%q);if(S&T)return 0;}
 return 1;
}
int main(int argc,char**argv){
 assert(argc==3);
 for(int q=3;q<=39;q+=4)for(int x=1;x<q;x++)for(int y=1;y<q;y++)if(x*y%q==1)inv[q][x]=y;
 U c=strtoull(argv[1],NULL,10),lim=strtoull(argv[2],NULL,10);
 assert((c==241||c==1081)&&lim<100000000000000000ULL);
 int qr[32][32]={{0}};
 for(int q=7;q<=31;q++)for(int j=1;j<q;j++)qr[q][j*j%q]=1;
 int labels[]={39,11,19,3,7,31,23,15,35,27};
 // Use the exceptional 13 factor at 11 and 19 first.
 for(U p=c==241?241:2641;p<lim;p+=3120){
   if(!qr[7][p%7]||!qr[11][p%11]||!qr[19][p%19]||!qr[23][p%23]||!qr[31][p%31])continue;
   if(c==241?(p%19!=1&&p%19!=17):(p%11!=1))continue;
   if(p%25==11 || (c==241?p%9==4:p%9==7))continue;
   if(!prime(p))continue;
   int j=0;for(;j<10;j++){
     int q=labels[j],s=q==11?c==241:q==19?c==1081:0;
     if(!ok(p,q,s)||!ok(p,q,1-s))break;
   }
   if(j==10){printf("witness %" PRIu64 "\n",p);return 0;}
 }
 puts("no candidate in filter range");
}
