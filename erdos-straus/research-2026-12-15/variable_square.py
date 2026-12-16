"""First successful k=t/gcd(t,(p-1)/4) in the two previously certified examples."""
from math import gcd
from sympy import divisors
from common_prime import cert
from monotone_seed import check


def test(p, goal, expected):
    cert(p)
    assert p % 24 == 1 and p%13 in (2,7)
    C=(p-1)//4
    V=divisors(C)
    for k in range(1,goal+1):
        rows=[]
        for v in V:
            if gcd(k,C//v)!=1: continue
            t=k*v
            assert gcd(t,C)==v
            m=52*t
            X=m*t+1
            assert p>k and gcd(p,m)==1 and X<m*m
            # No reciprocal exclusions are used in this enumeration.
            for which,h in enumerate(((-p)%m,(-pow(p,-1,m))%m)):
                if h*h>X or X%h:continue
                f,Q=(X//h,h) if which else (h,X//h)
                assert (p+f)%m==0 and f*Q==X
                assert (f+1)%(4*v)==(Q+1)%(4*v)==0
                a,b=(f+1)//(4*v),(Q+1)//(4*v)
                T=4*a*b-13*k*k
                assert T*v==a+b and 4*v<=13*k*k+5
                assert all((p-1)*s % m for s in (p-2,2*p-1))
                rows.append((v,f,Q))
                print('p,k,v,f,Q,a,b,T',p,k,v,f,Q,a,b,T)
                print('denominators', check(p,f,Q))
                print('q with k dividing p-q',[q for q in range(3,40,4) if (p-q)%k==0])
        if rows:
            assert k==goal and expected in rows
            return
    raise AssertionError('missed the positive control')


if __name__=='__main__':
    test(2783747959441,9,(3,227,167))
    test(42992302510081,83,(60,479,2692319))
