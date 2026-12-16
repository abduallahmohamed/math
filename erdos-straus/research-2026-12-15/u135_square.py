"""Parabolic exits, enumerating all eligible divisors on both sharp witnesses."""
from math import prod,isqrt
from sympy import divisors
from shared13 import cert
from least43gap import check
def test(p,d,fac):
    N=(p+d)//4
    assert N==prod(fac)
    for r in fac:cert(r)
    count=0;hits=[]
    for B in divisors(N):
        Q=N//B
        if Q%4!=3:continue
        count+=1
        g=isqrt((d*N-B)//4)
        if 4*g*g!=d*N-B:continue
        for f in (p+2*d-8*g,p+2*d+8*g):
            if f>0:
                check(p,f,Q)
                assert ((p+f)//4)**2==4*B*((f*Q-1)//4)
                hits.append((B,f,Q))
    print(p,d,count,hits)
    return hits
for r in (79777,4733437):
    U=137**5*r; V=(71*U-1)//6
    p=4544*U-135
    assert not test(p,71,[2]*5+[3,V])
    assert not test(p,135,[2]*4+[71]+[137]*5+[r])
# A positive control for the square identity, without the miss hypotheses.
for Q in range(3,200,4):
    d=135
    H=(d*Q-1)//4
    B=16*H
    p=4*B*Q-d
    from sympy import isprime
    if isprime(p):
        cert(p)
        from shared13 import ff
        assert test(p,d,ff(B*Q))
        break
else:raise AssertionError
