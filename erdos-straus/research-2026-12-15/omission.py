"""Deterministic obstruction by omitting a nonsquare. Prime shifts q = 3 mod 4."""
from collections import Counter
from functools import lru_cache
from math import gcd,prod
from sympy import divisors, factorint, primerange, isprime
from hole_blocks import ratios
from dual import triple

@lru_cache(16384)
def factors(n):
    return tuple(int(r) for r,e in factorint(n).items() for _ in range(e))
def parts(p,q,f):
    W=(p+q)//4 if f==6 else (q*p+1)//4
    H=gcd(W,(q+1)//4)
    J=(q+1)//(4*H)
    S=list(r%q for r in factors(W//H))
    if f==6:S.append(pow(p,-1,q))
    a=[x for x in S if pow(x,(q-1)//2,q)==1]
    b=[x for x in S if pow(x,(q-1)//2,q)==q-1]
    assert len(a)+len(b)==len(S) and len(b)%2==0 and prod(S)%q==J
    B=set(ratios(H,q))
    assert all(pow(x,(q-1)//2,q)==1 for x in B)
    return a,b,B,J
def rule(p,q,f):
    a,b,B,J=parts(p,q,f)
    if not b:return 'square'
    ell=(q-1)//2
    pending={-x%q for x in b}
    for d in divisors(ell):
        if d==1:continue
        k=ell//d
        T={pow(y,k,q) for y in B}
        s=sum(pow(x,k,q)!=1 for x in a)
        n=sum(pow(-x,k,q)!=1 for x in b)
        if len(T)+2*s+n>d:continue
        pending={x for x in pending if pow(x*pow(J,-1,q),k,q) in T}
        if not pending:return 'undecided'
    return 'forced'
def exact_small(p,q,f):
    a,b,B,J=parts(p,q,f)
    assert J==1
    if not b:return 'square'
    if q in (3,7):return 'forced'
    pair={11:[2,6],23:[5,14]}[q]
    if all(x==1 for x in a) and sorted(b)==pair:return 'pair'
    return 'forced'
def enumerate_hit(p,q,f):
    W=(p+q)//4 if f==6 else (q*p+1)//4
    for x in divisors(W):
        for y in divisors(W//x):
            if (x+y)%q==0:
                triple(p,1 if f==6 else 2,(x,y,q));return True
            if f==6 and (x+p*y)%q==0:
                triple(p,6,(y,W//(x*y),q));return True
    return False
def run(P,Q):
    stats=Counter();examples={}
    for p in P:
        for q in Q:
            if q>=p:continue
            for f in (2,6):
                h=enumerate_hit(p,q,f)
                r=rule(p,q,f)
                assert r=='undecided' or h==(r=='forced')
                stats['all',r,h]+=1
                if q in (3,7,11,23):
                    x=exact_small(p,q,f)
                    assert h==(x=='forced')
                    stats[q,x,h]+=1
                    if x=='pair':examples.setdefault((q,f),(p,parts(p,q,f)[:2]))
    print('inputs',len(P),'prime shifts',Q)
    for group in ('all',3,7,11,23):
        print(group,sorted((x,h,v) for (g,x,h),v in stats.items() if g==group))
    print('paired examples',sorted(examples.items()))
    assert stats['all','forced',True] and stats['all','square',False]
if __name__=='__main__':
    Q=[q for q in primerange(3,56) if q%4==3]
    run([p for p in primerange(73,50001) if p%24==1],Q)
    with open('big.check') as fp:run([int(l.split()[0]) for l in fp],Q)
