/* Exhaust the branches where one extra prime and one split might not suffice.
   Only the first five unshared primes are chosen, with multiplicity. */
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
typedef long long I;
typedef unsigned long long Mask;
enum {D=1000000, P=5000};
static int spf[D+1],shared[D+1],list[P+1],count,q,f,inv[340],by_m[340],prefix[5];
static I top,pmax,pref,steps,valid,danger[2],left[2];
static Mask bit(int x){return 1ULL<<x;}
static Mask translate(Mask m,int r){
 Mask z=0;
 for(;m;m&=m-1)z|=bit((__builtin_ctzll(m)*r)%q);
 return z;
}
static I gcd(I a,I b){while(b){I c=a%b;a=b;b=c;}return a;}
static int nonprivate(int r){
 if(q%r==0)return 1;
 for(int s=3;s<=55;s+=4){
   if((s!=q && ((q-s)/4)%r==0)||((q*s-1)/4)%r==0)return 1;
 }
 return 0;
}
static void inspect(I R,int tail){
 I W=R*tail,p=f==6 ? 4*W-q : (4*W-1)/q;
 assert(p%24==1 && p<=pmax && (f==6 ? 4*W==p+q : 4*W==q*p+1));
 if(p<=55 || gcd(p,q)>1)return;
 int C[16],n=5,H=1;
 for(int j=0;j<5;j++)C[j]=prefix[j];
 for(int t=tail;t>1;){
    int r=spf[t];t/=r;
    if(shared[r])H*=r;
    else {if(r<C[4])return;assert(n<16);C[n++]=r;}
 }
 if(n<6)return;
 valid++;
 Mask d=bit(1),sgn=d,neg=d,zero=d,all=d;
 for(int i=0;i<n;i++){
    int r=C[i]%q,s=inv[r];
    assert((r*s)%q==1);
    neg=neg|translate(neg,r)|translate(d,s);
    zero=translate(zero,r)|translate(zero,s)|sgn;
    sgn=translate(sgn,r)|translate(sgn,s);
    d|=translate(d,r);
    all|=translate(all,r)|translate(all,s);
 }
 Mask easy=neg|zero;
 for(int unit=0;unit<2;unit++){
    I L=1;
    if(unit){
       I g=gcd((p-1)/4,(q+1)/4),A=W,h;
       while((h=gcd(A,g))>1)A/=h;
       L=W/(A*g);
    }
    assert(H%L==0);
    int t=q-inv[(4*(W/L))%q];
    Mask F=bit(t)|bit(inv[t]);
    if(f==6)F|=bit(q-1);
    for(int h=H/L;h>1;){
       int r=spf[h];h/=r;r%=q;
       F|=translate(F,r)|translate(F,inv[r]);
    }
    if((F&all)&&!(F&easy)){
       danger[unit]++;
       int distinct=1;
       for(int i=1;i<n;i++)distinct+=C[i]!=C[i-1];
       if(distinct<4)continue;
       left[unit]++;
       printf("candidate %lld %d %d %d %d %lld\n",p,q,f,unit,H,L);
    }
 }
}
static void scan(I R,int start,int n){
 if(n==5){
    pref++;
    int m=f==6?6:6*q;
    assert(R*by_m[R%m]%m==1);
    int lo=prefix[4],hi=(int)(top/R);
    assert(top/R<=D);
    int a=(((q+1)/4)*by_m[R%m])%m;
    for(int t=lo+(a-lo%m+m)%m;t<=hi;t+=m){
      steps++;inspect(R,t);
    }
    return;
 }
 for(int k=start;k<count;k++){
    int r=list[k];
    I m=top/R;
    for(int j=n;j<6;j++)m/=r;
    if(!m)break;
    prefix[n]=r;scan(R*r,k,n+1);
 }
}
int main(int argc,char **argv){
 pmax=argc>1?atoll(argv[1]):100000000000LL;
 assert(pmax>55 && pmax<=100000000000LL);
 for(int i=2;i<=D;i++)if(!spf[i])for(int j=i;j<=D;j+=i)if(!spf[j])spf[j]=i;
 for(q=3;q<=55;q+=4){
    count=0;
    for(int r=2;r<=D;r++)if(spf[r]==r){
       shared[r]=nonprivate(r);
       if(!shared[r] && r<=P)list[count++]=r;
    }
    assert(list[0]>=17);
    for(f=2;f<=6;f+=4){
       int m=f==6?6:6*q;
       /* q and m need different inverses */
       for(int i=0;i<340;i++){
          by_m[i]=inv[i]=0;
          for(int j=1;j<m;j++)if(i*j%m==1){by_m[i]=j;break;}
       }
       for(int i=1;i<q;i++)for(int j=1;j<q;j++)if(i*j%q==1){inv[i]=j;break;}
       top=f==6?(pmax+q)/4:(pmax*q+1)/4;
       assert(top/17/17/17/17/P/P==0 && top/17/17/17/17/17<=D);
       pref=steps=valid=left[0]=left[1]=danger[0]=danger[1]=0;
       scan(1,0,0);
       printf("q %d side %d prefixes %lld tails %lld valid %lld raw %lld %lld left %lld %lld\n",q,f,pref,steps,valid,danger[0],danger[1],left[0],left[1]);fflush(stdout);
    }
 }
}
