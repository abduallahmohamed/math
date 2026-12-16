"""Incidence of actual successful states. No simulated moves between successes."""
from collections import Counter
from math import prod
from closure_check import cert, ff, divs
from monotone_seed import check,step

p=28730531314489
S={2,3,5,37}

def t(x):
    return prod(l**((e+1)//2) for l,e in Counter(ff(x)).items())

def analyze(f,h):
    Q=(4*h+1)//f
    N=(p+f)//4
    M=(p*Q+1)//4
    Y=N*N//h
    D=p*p+4*Y
    F=D//f
    pair={f,F}
    print('f Q Y',f,Q,Y,'kernel',t(Y)**2//Y,'D factors',sorted(ff(D)))
    fy={x for x in divs(D) if (p+x)%(4*t(Y))==0}
    fq={(4*z+1)//Q for z in divs(M*M) if (4*z+1)%Q==0}
    print('divisor counts D M^2',len(divs(D)),len(divs(M*M)))
    assert fy==fq==pair
    counts=[]
    for x,z in ((f,h),(F,M*M//h)):
        n=(p+x)//4
        assert n*n==Y*z and x*Q==4*z+1
        check(p,x,Q)
        r=min(ff(z))
        assert step(p,(x+4*r,Q+4*r),r,1)==(x,Q)
        hf={a for a in divs(n*n) if (4*a+1)%x==0}
        fh={d for d in divs(4*z+1) if (p+d)%(4*t(z))==0}
        print('label, divisors N^2 and 4H+1, H options',x,len(divs(n*n)),len(divs(4*z+1)),sorted(hf))
        assert fh=={x}
        assert hf==({422507813450,305261895217625} if x==111 else {z})
        counts.append(len(set(ff(z))-S))
    print('external counts',counts)
    return counts

if __name__=='__main__':
    cert(p)
    cert((p-1)//24)
    assert analyze(19,8713413922853)==[2,4]
    assert analyze(111,422507813450)==[1,6]
    assert analyze(111,305261895217625)==[2,3]
