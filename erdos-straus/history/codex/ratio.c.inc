// Historical implementation fragment. Requires the factorization prelude of testq.c.
static int inverses[512][512];
int ratio(List v,int q,int p,int twist){
 int S[512]={1},len=1;
 unsigned char seen[512]={0};seen[1]=1;
 for(int i=0;i<v.size;i++){
  int r=v.a[i]%q;
  if(r==1)continue;
  int u=inverses[q][r];
  assert(u>0);
  int n=len;
  for(int j=0;j<n;j++){
   int vals[]={S[j]*r%q,S[j]*u%q};
   for(int l=0;l<2;l++){
    int x=vals[l];
    if(x==q-1 || (twist && (x+p)%q==0))return 1;
    if(!seen[x]){seen[x]=1;S[len++]=x;}
   }
  }
 }
 return 0;
}
int main(){
 for(int q=3;q<=511;q+=4)for(int i=1;i<q;i++)for(int j=1;j<q;j++)if(i*j%q==1)inverses[q][i]=j;
 for(int r=2;r<=R;r++)if(!composite[r]){
  primes[np++]=r;
  for(num u=(num)r*r;u<=R;u+=r)composite[u]=true;
 }
 long long p;
 while(scanf("%lld",&p)==1){
  assert(p>=25 && p<=100000000000LL && p%24==1);
  if(early(p))continue;
  int c=0;
  for(int q=3;q<=511;q+=4){
   if(ratio(fac((p+q)/4),q,p%q,1)||ratio(fac((q*p+1)/4),q,p%q,0)){c=q;break;}
  }
  if((!c||c>31)&&fac(p).size==1)printf("%lld %d\n",p,c);
 }
}
