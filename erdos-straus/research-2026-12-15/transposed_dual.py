"""Independently compare the tests at a common d to direct F1 and F2 rows."""
from math import gcd
from sympy import divisors,primerange
from dual import pairs
from progression import by_product
from transposed import reconstruct
from collections import Counter

def dual_tests(p,d,f):
    s=(d+(1 if f==1 else p))//4
    for z in divisors(s*s):
        if ((p if f==1 else 1)+4*z)%d:continue
        t=s*s//z if f==1 else z
        g=gcd(t,s)
        A,C=t//g,s//g
        assert (p*t+s)%d==0
        assert A*C<=s and s%(A*C)==0
        yield reconstruct(p,A,C,d,f)

def reference(p):
    R={1:set(),2:set()}
    for q in range(3,p,4):
        for A,B,C,D in pairs(p,q,1):
            if gcd(A,C)!=1:continue
            d=4*A*C*D-1
            if d<p:R[1].add((d,q,A,B,C,D))
    for q,A,B,C,D in by_product(p):
        if gcd(A,B)!=1:continue
        for X,Y in {(A,B),(B,A)}:
            d=4*X*C*D-p
            if d<p:R[2].add((d,q,X,Y,C,D))
    return R

if __name__=='__main__':
    count=Counter();example={}
    for p in primerange(73,900):
        if p%24!=1:continue
        R=reference(p)
        actual={1:set(),2:set()}
        for d in range(3,p,4):
            flags=[]
            for f in (1,2):
                rows=list(dual_tests(p,d,f))
                flags.append(bool(rows))
                for row in rows:actual[f].add((d,)+row)
            count[tuple(flags)]+=1
            example.setdefault(tuple(flags),(p,d))
        assert actual==R,(p,actual[1]^R[1],actual[2]^R[2])
    assert len(count)==4
    for tag in sorted(count):print(tag,count[tag],example[tag])
    p=10009;d=19
    from sympy import isprime
    S=(d+1)//4;N=(p+d)//4
    assert isprime(p) and gcd(S,N)==1 and (p+1)%d!=0
    assert all(list(dual_tests(p,d,f)) for f in (1,2))
    print('both without shared factors',p,d,S,N)
