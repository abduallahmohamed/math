/* Exhaust both orientations by scanning the smaller first label via R,t.
   This verifier is restricted to 146823601 and the two smaller controls. */
#include <stdint.h>
#include <stdio.h>
#include <assert.h>
typedef int64_t I;
static I inverse(I x,I m) {
    I a=0,b=1,r=m,s=x%m;
    while(s){I q=r/s;I v=a-q*b;a=b;b=v;v=r-q*s;r=s;s=v;}
    assert(r==1); return a<0?a+m:a;
}
static void run(I p){
    I all=0,keep=0;
    for(I R=1;R<=(p-1)/2;R++){
        I m=4*R,a=m-p%m,b=m-inverse(p,m),w=(a*b-1)/m;
        assert(a*b==1+m*w && w>0);
        for(int side=0;side<2;side++){
            I stride=side?b:a;
            for(I t=w+(side?stride:0);t<=R;t+=stride){
                if(R%t)continue;
                I f=side?a+m*((t-w)/b):a;
                if(f>=p)continue;
                I C=(p+f)/m;
                if(C%t==0 && t>1)continue;
                I u=t,v=C;
                while(v){I r=u%v;u=v;v=r;}
                if(u!=1)continue;
                I Q=side?b:b+m*((t-w)/a);
                assert((p+f)%m==0 && (__int128)f*Q==1+(__int128)m*t);
                all++;
                if(Q%6552!=5375)continue;
                /* R' = M/t in the swapped orientation. */
                __int128 M=((__int128)p*Q+1)/4;
                assert(M%t==0);
                if(R%1638==0 || (M/t)%1638==0){
                    keep++;
                    if(keep<=3)printf("p,f,Q,original,swapped %lld %lld %lld %d %d\n",(long long)p,(long long)f,(long long)Q,R%1638==0,(M/t)%1638==0);
                }
            }
        }
    }
    assert((p==9886801 && all==112 && keep==0) ||
           (p==22859761 && all==197 && keep==3) ||
           (p==146823601 && all==260 && keep==0));
    printf("p, total and retaining either way %lld %lld %lld\n",(long long)p,(long long)all,(long long)keep);
}
int main(void){run(9886801);run(22859761);run(146823601);return 0;}
