#include <stdio.h>
#include <assert.h>
#include <stdint.h>
// Test whether some successful pair has r | M, including cases where only
// the larger first label carries r. No conjectural cutoff. The small-N branch uses an exact sieve.
using I=long long;
using W=__int128;
struct Search {
    I p,d,r,inv,root=0,pairs=0,tests=0,small=0;
    bool hit=false;
    I onlyN=0;
    Search(I P,I D,I R):p(P),d(D),r(R) {
        assert((p+d)%(4*r)==0);
        for(inv=1;inv<r && inv*d%r!=1;inv++){}
        assert(inv<r);
        while((root+1)*(root+1)<=p/2) ++root;
    }
    // A,C are coprime in the canonical representation. Extra noncanonical
    // choices do not affect the test: H=A^2 D and N=ACD imply H|N^2.
    bool accepts(I A,I C,I D) {
        I N=A*C*D, f=4*N-p;
        assert(0<f && f<p);
        W z=(W)4*A*A*D+1;
        if(z%f) return false;
        W Q=z/f;
        if(((p%(4*r))*(Q%(4*r))+1)%(4*r)){
            if(N%r==0)++onlyN;
            return false;
        }
        assert(Q%4==3 && Q<=INT64_MAX);
        printf("hit %lld %lld %lld %lld %lld %lld %lld\n",p,r,A,C,D,f,(I)Q);
        return hit=true;
    }
    void smaller_has_r() {
        // N=rj. Test every H|N^2 once, using the prime factors of N.
        // Precompute smallest prime factors of j and recurse on valuations.
        I top=p/(2*r);
        I *spf=new I[top+1]();
        for(I i=2;i<=top;i++) if(!spf[i])
            for(I j=i;j<=top;j+=i) if(!spf[j])spf[j]=i;
        for(I j=p/(4*r)+1;j<=top && !hit;j++){
            I x=j,N=r*j,f=4*N-p;
            I primes[32],powers[32],m=0;
            while(x>1){
                I l=spf[x]; primes[m]=l; powers[m]=0;
                do{x/=l;++powers[m];}while(x%l==0);
                ++m;
            }
            I i=0;
            while(i<m && primes[i]!=r)++i;
            if(i==m){primes[m]=r;powers[m++]=0;}
            ++powers[i];
            // H | N^2, test 4H+1 mod f by exact multiplication.
            auto visit=[&](auto&& self,I k,W H)->void {
                if(hit)return;
                if(k==m){
                    ++small;
                    if((4*H+1)%f)return;
                    I a=N,b=(I)(H%N);
                    while(b){I t=a%b;a=b;b=t;}
                    I A=(I)(H/a),C=N/a;
                    assert(a%A==0);
                    accepts(A,C,a/A);
                    return;
                }
                for(I e=0;;e++){
                    self(self,k+1,H);
                    if(e==2*powers[k] || hit)break;
                    H*=primes[k];
                }
            };
            visit(visit,0,1);
        }
        delete[] spf;
    }
    void pair(I A,I C){
        if(A%r==0)return;
        assert((A*d-C)%r==0);
        ++pairs;
        I product=A*C;
        for(I D=p/(4*product)+1;D<=p/(2*product);++D){
            ++tests;
            if(accepts(A,C,D))return;
        }
    }
    void smaller_lacks_r() {
        for(I A=1;A<=root && !hit;A++){
            I start=d*A%r;
            for(I C=start?start:r;C<=p/(2*A) && !hit;C+=r)pair(A,C);
        }
        for(I C=1;C<=root && !hit;C++){
            I start=root+1+(inv*C-root-1+r*(root/r+2))%r;
            for(I A=start;A<=p/(2*C) && !hit;A+=r)pair(A,C);
        }
    }
    void run(){
        smaller_has_r();
        if(!hit)smaller_lacks_r();
        printf("p r small-divisors pairs triples N-only hit %lld %lld %lld %lld %lld %lld %d\n",p,r,small,pairs,tests,onlyN,hit);
    }
};
int main(){
    // 73 has (f,Q)=(7,3) sharing 5. 1672609 shares 37 only on swap.
    Search a(73,7,5);a.run();assert(a.hit);
    Search c(73,15,11);c.smaller_lacks_r();assert(c.hit && c.tests);
    Search nc(73,7,2);nc.smaller_has_r();assert(nc.onlyN);
    Search b(1672609,87,37);
    b.run();assert(b.hit && b.tests);
    I candidates[]={644447,5281};
    for(I r:candidates) {
        Search s(13613298169LL,259,r);
        s.run();
        assert(!s.hit && !s.onlyN);
    }
}
