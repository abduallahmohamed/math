/* Search for one obstruction, only after full verification use a candidate. */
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
static const int pr[]={2,3,5,7,11,13,19,23,31};
static int allowed(U a,U L){
 if(gcd(a,L)!=1)return 0;
 for(int i=3;i<9;i++){
  int l=pr[i];
  if(l!=13 && !(L%l) && power(a%l,(l-1)/2,l)!=1)return 0;
 }
 for(int q=3;q<=39;q+=4)for(int s=0;s<2;s++){
  U n=(s?q*a+1:a+q)/4, B=gcd(n,L/4), v=B;
  U S=2;
  for(int i=0;i<9&&v>1;i++){
   while(v%pr[i]==0){S=step39(S,q,pr[i]%q);v/=pr[i];}
  }
  assert(v==1);
  if(s || !(L%q)){
   // n modulo q is fixed, and B is invertible. Treat the rest as one block.
   S=step39(S,q,(n/B)%q);
   if(S&(1ULL<<(q-(s?1:a%q))))return 0;
  }else{
   // H/B ranges over the signed products of B.
   if(S&(1ULL<<(q-inv[q][4*B%q])))return 0;
  }
 }
 return 1;
}
#define BOUND 997
#define BL 65536
static unsigned char out[BL];
static int period[24000],off[24000],cnt;
static void push(U a,U L,int r,int x){
 assert(cnt<24000);
 period[cnt]=r;off[cnt++]=(x+r-a%r)*power(L%r,r-2,r)%r;
}
static void setup(U a,U L){
 cnt=0;
 for(int r=17;r<=BOUND;r++)if(L%r && prime(r)){
   push(a,L,r,0);
   if(r==23||r==31)for(int x=1;x<r;x++)if(power(x,r/2,r)!=1)push(a,L,r,x);
   for(int q=3;q<=39;q+=4)if(q%r)for(int s=0;s<2;s++){
    U n=(s?q*a+1:a+q)/4, B=gcd(n,L/4), v=B, S=2;
    for(int i=0;i<9&&v>1;i++)while(v%pr[i]==0){S=step39(S,q,pr[i]%q);v/=pr[i];}
    S=step39(S,q,r%q);
    int target=q-inv[q][4*B*r%q];
    if(s||L%q==0){
      S=step39(S,q,(n/B%q)*inv[q][r%q]%q);
      target=q-(s?1:a%q);
    }
    if(S&(1ULL<<target))push(a,L,r,r-power(q%r,s?r-2:1,r));
   }
 }
}
int main(int argc,char**argv){
 assert(argc==3);
 for(int q=3;q<=39;q+=4)for(int x=1;x<q;x++)for(int y=1;y<q;y++)if(x*y%q==1)inv[q][x]=y;
 U c=strtoull(argv[1],NULL,10),lim=strtoull(argv[2],NULL,10);
 assert((c==241||c==1081)&&lim<100000000000000000ULL);
 int qr[32][32]={{0}};
 for(int q=7;q<=31;q++)for(int j=1;j<q;j++)qr[q][j*j%q]=1;
 int labels[]={39,11,19,3,7,31,23,15,35,27};
 U L=82162080,rem[30000];int n=0;
 for(U x=c;x<L;x+=1560)if((c==241?x%11==1:(x%19!=4&&x%19!=6&&x%19!=11&&x%19!=16))&&allowed(x,L)){assert(n<30000);rem[n++]=x;}
 fprintf(stderr,"residue classes %d\n",n);
 for(int b=0;b<n;b++){
  setup(rem[b],L);
  for(U block=0;block*L<lim;block+=BL){
   for(int i=0;i<BL;i++)out[i]=0;
   for(int z=0;z<cnt;z++){
      int r=period[z];
      for(int i=(off[z]+r-block%r)%r;i<BL;i+=r)out[i]=1;
   }
   for(int i=0;i<BL;i++)if(!out[i]){
   U p=(block+i)*L+rem[b];if(p>=lim)break;
   if(!qr[23][p%23]||!qr[31][p%31]||p%25==11)continue;
   // Necessary individual prime conditions on the three residuals.
   U A=(p+39)/40,W=(c==241?p+19:19*p+1)/260,V=(c==241?11*p+1:p+11)/156;
   int bad=0;
   for(int h=2;h<=200;h++){
     if(A%h==0 && h%39!=1 && h%39!=p%39){bad=1;break;}
     if(V%h==0 && h%11!=1 && h%11!=6){bad=1;break;}
     if(W%h==0 && h%19!=1 && h%19!=13 && ((c==241&&p%19==17)||(h%19!=3&&h%19!=9))){bad=1;break;}
   }
   if(bad||!prime(p))continue;
   int j=0;for(;j<10;j++){
     int q=labels[j],s=q==11?c==241:q==19?c==1081:0;
     if(!ok(p,q,s)||!ok(p,q,1-s))break;
   }
   if(j==10){printf("witness %" PRIu64 "\n",p);return 0;}
 }
 }}
 puts("no candidate in filter range");
}
