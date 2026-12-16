/* Local CRT implications for simultaneous N and M misses in the F=39 branch. */
#define main imported_main
#include "pattern_exact.c"
#undef main
static U add(U S,int q,int r){
 U m=S;
 while(m){int x=__builtin_ctzll(m);m&=m-1;S|=1ULL<<(x*r%q);S|=1ULL<<(x*inv[q][r]%q);}
 return S;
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
   while(v%pr[i]==0){S=add(S,q,pr[i]%q);v/=pr[i];}
  }
  assert(v==1);
  if(s || !(L%q)){
   // n modulo q is fixed, and B is invertible. Treat the rest as one block.
   S=add(S,q,(n/B)%q);
   if(S&(1ULL<<(q-(s?1:a%q))))return 0;
  }else{
   // H/B ranges over the signed products of B.
   if(S&(1ULL<<(q-inv[q][4*B%q])))return 0;
  }
 }
 return 1;
}
static U curr[2000000],tmp[2000000];
int main(int argc,char**argv){
 for(int q=3;q<=39;q+=4)for(int x=1;x<q;x++)for(int y=1;y<q;y++)if(x*y%q==1)inv[q][x]=y;
 assert(argc>=2);
 U L=1560;int n=1;curr[0]=strtoull(argv[1],NULL,10);
 for(int j=2;j<argc;j++){
  int l=atoi(argv[j]),m=0;
  assert(L<((U)-1)/l/40);
  for(int i=0;i<n;i++)for(int k=0;k<l;k++){
   U a=curr[i]+k*L;
   if(allowed(a,L*l)){assert(m<2000000);tmp[m++]=a;}
  }
  n=m;L*=l; for(int i=0;i<n;i++)curr[i]=tmp[i];
  printf("factor %d modulus %" PRIu64 " survivors %d sample",l,L,n);
  for(int i=0;i<n&&i<5;i++)printf(" %" PRIu64,curr[i]);
  puts("");fflush(stdout);
  if(!n || n>=150000)break;
 }
}
