/* Exhaust oriented rows f < p, with 71 | M. The three disjoint cases
   are 71 | s, 71 ∤ s and 71 | a, or 71 ∤ sa and a = 10c (mod 71).
   Columns: p, type, candidate index, f, Q, s, a, c. Zero f ends each case.
   All scalar products below use p<4e9, N<p/2 and a,c<=N. */
#include <stdio.h>
#include <stdint.h>
#include <assert.h>
#include <stdlib.h>
typedef unsigned long long Z;
static Z gcd0(Z a,Z b){while(b){Z t=a%b; a=b;b=t;}return a;}
static void scan(Z p,int type){
    Z count=0,C=type==0?71:1;
    for(Z u=1; 2*C*u*u<p; ++u)for(int flip=0;flip<2;flip++){
        Z t=u+flip,step=1;
        if(type==1){
            if(!flip){if(u%71) continue;}
            else {if(!(u%71))continue; t+= (71-t%71)%71;step=71;}
        }
        if(type==2){
            if(!(u%71)) continue;
            Z rem=(flip?10:64)*u%71;
            t+=(rem+71-t%71)%71;step=71;
        }
        for(;2*C*u*t<p;t+=step){
            if(gcd0(u,t)!=1)continue;
            Z a=flip?t:u,c=flip?u:t;
            const Z m=4*C*u*t, top=(2*p-1)/m;
            for(Z k=p/m+1;k<=top;k++){
                if(type&&k%71==0)continue;
                Z f=m*k-p;
                count++;
                if((a*p+c)%((type==2?71:1)*f))continue;
                Z s=k*C,Q=(4*s*a*a+1)/f;
                assert(Q*f==4*s*a*a+1 && Q%284==223);
                printf("%llu %d %llu %llu %llu %llu %llu %llu\n",
                    p,type,count,f,Q,s,a,c);

            }
        }
    }
    printf("%llu %d %llu 0 0 0 0 0\n",p,type,count);

}
int main(int argc,char**argv){
    for(int i=1;i<argc;i++){
        Z p=strtoull(argv[i],0,10);
        assert(p<4000000000ULL && p%71==7 && p%4==1);
        for(int type=0;type<3;type++)scan(p,type);
        fflush(stdout);
    }
}
