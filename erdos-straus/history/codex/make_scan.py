from pathlib import Path
body=Path('independent.c').read_text().split('int main()')[0].replace('1000000','4000000').replace('primes[100000]','primes[350000]')
Path('testq.c').write_text(body+r'''
int main(){
 for(int r=2;r<=R;r++)if(!composite[r]){
  primes[np++]=r;
  for(num u=(num)r*r;u<=R;u+=r)composite[u]=true;
 }
 long long p;
 while(scanf("%lld",&p)==1){
  assert(p>=25 && p<=100000000000LL && p%24==1);
  if(early(p))continue;
  int a=0,b=0,c=0;
  for(int q=3;q<=511;q+=4){
   List v=fac((p+q)/4);
   bool hit=test(&v,0,1,1,q,p%q,false);
   if(!hit){List w=fac((q*p+1)/4);hit=test(&w,0,1,1,q,p%q,false);}
   if(!c&&(hit||test(&v,0,1,1,q,p%q,true)))c=q;
   if(!b&&hit)b=q;
   if(!composite[q]&&hit){a=q;break;}
  }
  if((!a||a>31)&&fac(p).size==1)printf("%lld %d %d %d\n",p,a,b,c);
 }
}
''')
