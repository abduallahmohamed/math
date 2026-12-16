"""Exact no-hit signatures through 23, including the order-three exception at 19."""
from omission import *
from itertools import combinations_with_replacement as multisets
from sympy import jacobi_symbol

def exceptional(a,b,J):
    # x^3 is the projection on the quotient of the squares by the order-3 subgroup.
    return (J==5 and len(b)==2 and all(pow(x,3,19)==1 for x in a)
            and all(pow(-x,3,19)==pow(5,-3,19) for x in b))

def finite():
    q=19
    G=range(1,q)
    R=[x for x in G if pow(x,9,q)==1 and x!=1]
    T=[x for x in G if pow(x,9,q)==q-1 and x!=q-1]
    tabs={};counts=Counter()
    for J in (1,5):
        H=5//J
        limit=9-len(ratios(H,19))
        for n in range(2,limit+1,2):
            for s in range((limit-n)//2+1):
                for b in multisets(T,n):
                    for a in multisets(R,s):
                        if prod(a)*prod(b)%19!=J or exceptional(a,b,J):continue
                        # Every assignment is a quotient of two ordinary subset products.
                        D={1}
                        for x in a+b+(() if H==1 else (5,)):
                            D|={r*x%19 for r in D}
                        if not any(19-x in D for x in D):
                            tabs[J,a,b]=True;counts[J,n,s]+=1
    print('19 exceptional tables excluding projected family',sorted(counts.items()))
    print('totals at J=1,5',*[sum(v for (j,n,s),v in counts.items() if j==J) for J in (1,5)])
    return tabs

def classify(p,q,f,tabs):
    if q in (3,7,11,23):return exact_small(p,q,f)
    if q==15:
        W=(p+q)//4 if f==6 else (q*p+1)//4
        return 'forced' if any(jacobi_symbol(x,q)==-1 for x in factors(W)) else 'square'
    assert q==19
    a,b,B,J=parts(p,q,f)
    if not b:return 'square'
    if exceptional(a,b,J):return 'projected'
    a=tuple(sorted(x for x in a if x!=1))
    return 'finite' if (J,a,tuple(sorted(b))) in tabs else 'forced'

def control(P,tabs):
    stats=Counter();ex={}
    for p in P:
        for q in (3,7,11,15,19,23):
            for f in (2,6):
                c=classify(p,q,f,tabs)
                h=enumerate_hit(p,q,f)
                assert h==(c=='forced'), (p,q,f,c,h)
                stats[q,c]+=1
                if q==19 and c in ('projected','finite'):
                    ex.setdefault((c,f),(p,parts(p,q,f)[:2]))
    print('checks',len(P),sum(stats.values()),'at 15 and 19',sorted((q,c,v) for (q,c),v in stats.items() if q in (15,19)))
    print('q=19 examples',sorted(ex.items()))
    assert stats[19,'finite'] and stats[19,'square']

if __name__=='__main__':
    tabs=finite()
    control([p for p in primerange(73,50001) if p%24==1],tabs)
    with open('big.check') as fp:control([int(l.split()[0]) for l in fp],tabs)
