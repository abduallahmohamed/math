// Targeted counterexample search. n < p/2, p < 10^7 so 4n^2+1 fits int64.
#include <stdio.h>
#include <assert.h>
#include <stdbool.h>
#include <stdlib.h>
typedef long long I;
int lp[10000001];
int p,r,n,f;
I cnt,probes,hits,keepn,keepm;
bool full;
int power(int a, int e) {
    I x=a,y=1;
    for (;e;e>>=1,x=x*x%p) if (e&1) y=y*x%p;
    return (int)y;
}
bool test(int a,I h){
    if(a==1){
        probes++;
        if ((4*h+1)%f) return false;
        hits++;
        I q=(4*h+1)/f;
        bool N=n%r==0,M=(p%r*(q%r)+1)%r==0;
        keepn+=N; keepm+=M;
        if(full && (N||M||hits==1)) printf("hit f=%d q=%lld h=%lld n=%d N=%d M=%d\n",f,q,h,n,N,M);
        return N||M;
    }
    int b=lp[a],i=0;
    do {a/=b; i+=2;} while(a%b==0);
    bool any=false;
    for(;i>=0;i--){
        if(test(a,h)){
            if(!full)return true;
            any=true;
        }
        if(i)h*=b;
    }
    return any;
}
bool row(int x){
    n=x;f=4*n-p;
    assert(f>0 && f<p);
    cnt++;
    return test(n,1);
}
bool solve(){
    cnt=probes=hits=keepn=keepm=0;
    if(!full){
        for(int x=p/4+1;x<=p/2 && x<=p/4+128;x++) if(row(x))return true;
        for(int x=(p/(4*r)+1)*r;x<=p/2;x+=r)if(row(x))return true;
    }
    bool any=false;
    cnt=probes=hits=keepn=keepm=0;
    for(int x=p/4+1;x<=p/2;x++) if(row(x)){
        if(!full)return true;
        any=true;
    }
    assert(cnt==p/4);
    printf("p=%d r=%d counts n=%lld probes=%lld hits=%lld keepN=%lld keepM=%lld\n",p,r,cnt,probes,hits,keepn,keepm);
    fflush(stdout);
    return any;
}
int main(int argc,char**argv){
    assert(argc>=2);
    int bound=atoi(argv[1]);assert(bound>0 && bound<=10000000);

    for(int i=2;i<=bound;i++)if(!lp[i])for(int j=i;j<=bound;j+=i)if(!lp[j])lp[j]=i;
    full=argc==2;
    int seen=0;
    for(p=full?bound:73;p<=bound;p+=24){
        if(lp[p]!=p)continue;
        assert(p%24==1);
        for(r=2;power(r,p/2)==1;r++){}
        if(!full && r<atoi(argv[2]))continue;
        seen++;
        if(!solve())return 0;
    }
    if(!full)printf("bounded check p<=%d min_r=%s eligible=%d none missed\n",bound,argv[2],seen);
}
