/* Separately test the least-residue restriction, presieving necessary conditions. */
#define main other_main
#include "pattern_exact.c"
#undef main
static U invmod(U a,U m){
 U b=m,x=1,y=0;
 while(b){U t=a/b,f=a%b,g=(x+m-mul(t,y,m))%m;a=b;b=f;x=y;y=g;}
 assert(a==1);return x;
}
static U minimum_lifts(U p){
 U best=UINT64_MAX;
 for(U n=1;52*n*(52*n)<=p;n++){
  U m=52*n,d=m-p%m,Q=invmod(d,m),A=(d*Q-1)/m;
  assert(A&&d%52==19&&Q%52==11);
  if(n%A==0)return 0;
  if(A<n&&best>1){
   for(U t=A+d;t<=n && ((W)m*t+1)*((W)m*t+1)<=(W)p*d*d;t+=d)
      if(n%t==0&&(t-A)/d<best)best=(t-A)/d;
   for(U t=A+Q;t<=n && ((W)m*t+1)*((W)m*t+1)<=(W)p*Q*Q;t+=Q)
      if(n%t==0&&(t-A)/Q<best)best=(t-A)/Q;
  }
 }
 return best;
}
#define MAXR 50000
#define CH 131072
static unsigned char notprime[MAXR+1],out[CH];
static void remove_class(U offset,int r,U lo,int len){
 int i=(offset+r-lo%r)%r;
 for(;i<len;i+=r)out[i]=1;
}
int main(int argc,char**argv){
 assert(argc==3);
 U lo=strtoull(argv[1],0,10),hi=strtoull(argv[2],0,10),step=82162080;
 assert(lo>0&&lo<hi&&hi<=1000000000);
 for(int q=3;q<=19;q+=4)for(int x=1;x<q;x++)for(int y=1;y<q;y++)if(x*y%q==1)inv[q][x]=y;
 for(int i=2;i*i<=MAXR;i++)if(!notprime[i])for(int j=i*i;j<=MAXR;j+=i)notprime[j]=1;
 U b[11];for(int a=0;a<11;a++)assert(scanf("%" SCNu64,&b[a])==1);
 int cases=0;
 for(;lo<hi;lo+=CH)for(int a=0;a<11;a++){
  int len=hi-lo>CH?CH:hi-lo;
  for(int i=0;i<len;i++)out[i]=0;
  for(int r=2;r<=MAXR;r++)if(!notprime[r]&&step%r){
    U t=invmod(step%r,r);
    remove_class((r-b[a]%r)*t%r,r,lo,len);
    for(int q=3;q<=19;q+=4){
       if(q==15)continue;
       /* At 3,7 a nonsquare prime yields a hit using forced factors.
          At M11 and N19 restrict by the full-miss residue profiles. */
       int x=r%q;
       if(q==3&&x!=2)continue;
       if(q==7&&(x==1||x==2||x==4))continue;
       if(q==11&&(x==1||x==6))continue;
       if(q==19&&(x==1||x==3||x==9||x==13))continue;
       if(q!=11)remove_class((r-(b[a]+q)%r)*t%r,r,lo,len);
       if(q!=19)remove_class((r-(b[a]+invmod(q,r))%r)*t%r,r,lo,len);
    }
  }
  for(int i=0;i<len;i++)if(!out[i]){
   U p=b[a]+step*(lo+i);
   if(!prime(p))continue;
   int q=3;
   for(;q<=19;q+=4)if(hit(p,q,1)||hit(p,q,2))break;
   if(q<=19)continue;
   cases++;
   U z=minimum_lifts(p);
   if(z)printf("lift %" PRIu64 " %" PRIu64 " %d %" PRIu64 "\n",p,lo+i,a,z);
   if(z>1){printf("stopped %d\n",cases);return 0;}
  }
 }
 printf("completed %d\n",cases);
}
