/* Candidate search only. Independent python verification is required. */
#define main old_main
#include "pattern_exact.c"
#undef main
static int inv63[64][64];
static U extend(U S,int q,int r){
 U m=S;
 while(m){int x=__builtin_ctzll(m);m&=m-1;S|=1ULL<<(x*r%q);S|=1ULL<<(x*inv63[q][r]%q);}
 return S;
}
static int ok63(U p,int q,int s){
 U n=(s?p*q+1:p+q)/4,T=1ULL<<(q-(s?1:p%q)),S=2;
 for(int v=2;v<=43;v++)while(n%v==0){S=extend(S,q,v%q);if(S&T)return 0;n/=v;}
 if(extend(S,q,n%q)&T)return 0;
 nf=0;factor(n);
 for(int i=0;i<nf;i++){S=extend(S,q,arr[i]%q);if(S&T)return 0;}
 return 1;
}
int main(int argc,char**argv){
 assert(argc==3);
 for(int q=3;q<=63;q+=4)for(int x=1;x<q;x++)for(int y=1;y<q;y++)if(x*y%q==1)inv63[q][x]=y;
 U start=strtoull(argv[1],NULL,10),lim=strtoull(argv[2],NULL,10);
 assert(lim<290000000000000000ULL);
 int qr[32][32]={{0}};
 for(int q=7;q<=31;q++)for(int j=1;j<q;j++)qr[q][j*j%q]=1;
 int labels[]={63,39,11,19,3,7,31,23,15,35,27};
 for(U p=1238161+1441440*start;p<lim;p+=1441440){
   if(!qr[19][p%19]||!qr[23][p%23]||!qr[31][p%31])continue;
   if(p%25==11 || p%167==63 || p%167==104)continue;
   U Z=(p+63)/208,A=(p+39)/40,V=(p+11)/156,W1=(19*p+1)/260;
   if(!(Z%5&&A%7&&Z%11&&Z%13&&V%7&&V%13&&W1%7&&W1%11&&W1%13))continue;
   if(!prime(p))continue;
   int j=0;for(;j<11;j++){
     int q=labels[j],s=q==19;
     if(!ok63(p,q,s)||(q!=63&&!ok63(p,q,1-s)))break;
   }
   if(j==11){printf("witness %" PRIu64 "\n",p);return 0;}
 }
 puts("no candidate in filter range");
}
