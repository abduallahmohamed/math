"""Exact classifications for the fixed D at shift 51. No assumption that r is prime."""
from linear51 import *
from itertools import product
from collections import Counter
from sympy import divisors
from promotion import lucas, blocks, direct, triple

G={x for x in range(1,51) if gcd(x,51)==1}
J=[23,23,73,73,151]
def low(A,blocked):
    # Entries indexed by blocked can hide several primes. Do not count these
    # entries as single bases in the small group, even for the sufficient test.
    best=3
    for places in product(range(3),repeat=len(A)):
        a,b=[prod(v for v,t in zip(A,places) if t==i) for i in (0,1)]
        if (a+b)%51:continue
        for i in range(3):
            if any(places[k]==i for k in blocked):continue
            best=min(best,len({v for v,t in zip(A,places) if t==i}))
    return best
def classes():
    E={d%51 for d in divisors(D)}
    safe={x for x in G if all(d*x%51 not in [50,38] for d in E)}
    # C=1/4=13, -C=38; -C is not a square modulo 3.
    assert D*1171%51==13 and all(x*x%51!=38 for x in G)
    assert safe=={41}|{pow(7,i,51) for i in range(-2,5)}
    assert all(41*x%51 not in safe for x in safe-{41,1})
    assert pow(7,16,51)==1 and pow(7,8,51)!=1 and 41*41%51==49
    hard={x for x in G if low(J+[x,49*pow(x,-1,51)%51],{5,6})>1}
    assert hard=={1,7,49}
    assert low(J+[1171],set())==low(J+[7,7],set())==low(J+[7,109],set())==2
    print('all divisors must stay in these classes to prevent zero cost',sorted(safe))
    print('all divisors must stay in these classes to prevent cost <=1',sorted(hard))
    return safe,hard

def patterns(safe,hard):
    # Search multisets of the nonidentity classes. Every subproduct must be safe.
    counts=Counter()
    def extend(A,S):
        if prod(A)%51==49:
            counts[len(A),2 if S<=hard else 1]+=1
        assert len(A)<=6
        for x in sorted(safe-{1}):
            if A and x<A[-1]:continue
            U=S|{x*y%51 for y in S}
            if U<=safe:extend(A+[x],U)
    extend([],{1})
    print('multisets by (number of nonidentity occurrences, cost)',sorted(counts.items()))
    assert sum(counts[i,2] for i in range(7))==2

def examples():
    for u,v in [(919,6067),(823,5821)]:
        r=u*v
        p=(4*D*r-1)//51
        assert inputs((r-1171)//306)==(p,r)
        for n in (u,v,p):lucas(n)
        V,_,H,C=blocks(p,51,2,55,False)
        assert H==1 and C==V and direct(p,51,2,V,H,C,2)==2
        print('verified cost two with composite r',p,u,v,u%51,v%51)
    p=int(open('jump51.log').readline().split()[1])
    r=(51*p+1)//(4*D)
    assert r%1237==0 and gcd(modulus(51,55),D*r)==1
    x=23*73*1237
    assert x%51==50
    triple(p,2,(x,1,51))
    print('335-digit input, zero-cost split',x,D*r%x)
if __name__=='__main__':
    patterns(*classes())
    examples()
