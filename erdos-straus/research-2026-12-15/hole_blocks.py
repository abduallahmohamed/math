"""Shared factors, the exact one-cut sieve, and controls using full divisors."""
from math import gcd, prod, isqrt
from functools import lru_cache
from sympy import primerange, divisors, factorint
from full_group import trim, explicit, triple
from recurrence import shared, values
from offset import split
from collections import Counter

@lru_cache(65536)
def ratios(n,q):
    # r -> X,Y with XY dividing n and X/Y = r. Composite q allowed.
    out={}
    for d in divisors(n*n):
        g=gcd(d,n)
        out[d*pow(n,-1,q)%q]=(int(d//g),int(n//g))
    return out

def check(p,q,f,V,x,y,t):
    assert V%(x*y)==0 and (x-t*y)%q==0
    if f==6 and t==q-1:
        triple(p,1,(x,y,q))
    else:
        d=V*x//y
        assert (4*d+1)%q==0
        if f==2:
            g=gcd(d,(p*q+1)//4)
            triple(p,2,(d//g,(p*q+1)//4//g,q))
        else:
            g=gcd(d,(p+q)//4)
            triple(p,6,(d//g,g*g//d,q))
        if V==trim(p,q,f)[1]:explicit(p,q,f,d)

def goals(q,V,f):
    t=-pow(4*V,-1,q)%q
    return (t,q-1) if f==6 else (t,)

def forbidden(q,H,T):
    F={}
    for r,(a,b) in ratios(H,q).items():
        for t in T:
            u=t*pow(r,-1,q)%q
            F[u]=(a,b,t,False)
            F[pow(u,-1,q)]=(a,b,t,True)
    return F

def cut(C,q,F,x):
    y=C//x
    for a,b in ((1,1),(C,1),(x,1),(y,1),(x,y)):
        k=a*pow(b,-1,q)%q
        if k in F:
            i,j,t,flip=F[k]
            if flip:a,b=b,a
            return i*a,j*b,t

def admissible(C,q,F):
    G={x for x in range(1,q) if gcd(x,q)==1}
    if 1 in F or C%q in F:return set()
    return {x for x in G if x not in F and C*pow(x,-1,q)%q not in F
            and x*x*pow(C,-1,q)%q not in F}

def shape(C,q,F,U):
    # Necessary residue triples for a hit not found by any one cut.
    for x in U:
        for y in U:
            if x*pow(y,-1,q)%q in F and C*pow(x*y,-1,q)%q in U:
                return x,y,C*pow(x*y,-1,q)%q

def blocks(p,q,f,K,unit):
    W,V=trim(p,q,f)
    if not unit:V=W
    B=shared(V,q,K)
    C=split(V,B)
    H=V//C
    assert gcd(H,C)==1
    return V,B,H,C

def test(p,q,f,K,unit=True,control=False):
    V,B,H,C=blocks(p,q,f,K,unit)
    T=goals(q,V,f)
    F=forbidden(q,H,T)
    U=admissible(C,q,F)
    hit=cut(C,q,F,1)
    assert bool(hit)==(1 not in U)
    if control:
        actual=values(p,q)
        W=actual[1 if f==2 else 0]
        base=prod(int(r)**e for r,e in factorint(V).items()
                  if any(w%r==0 for s in range(3,K+1,4) for j,w in enumerate(values(p,s))
                         if (q,f==2)!=(s,j)))
        assert H==base and W%V==0
    ds=divisors(C)
    for d in ds:
        z=cut(C,q,F,d)
        assert bool(z)==(d%q not in U)
    if hit:kind='whole'
    else:
        hit=next((cut(C,q,F,int(d)) for d in factorint(C) if d%q not in U),None)
        if hit:kind='prime'
        else:
            hit=next((cut(C,q,F,d) for d in ds if d%q not in U),None)
            kind='cut' if hit else 'miss'
    R=ratios(V,q)
    good=next((t for t in T if t in R),None)
    if hit:
        assert good
        check(p,q,f,V,*hit)
    elif good:
        x,y=R[good]
        check(p,q,f,V,x,y,good)
        assert shape(C,q,F,U)
        assert sum(factorint(C).values())>=3
        kind='three'
    return kind,(V,H,C,len(U),len(F))

def six():
    for line in open('full_group.log'):
        if not line.startswith('incomplete'):continue
        p=int(line.split()[1])
        q,f=map(int,line.rstrip().rstrip(')').replace(',','').split()[-2:])
        V,B,H,C=blocks(p,q,f,143,True)
        W,_=trim(p,q,f)
        S=ratios(V,q)
        t=goals(q,V,f)[0]
        holes=sorted(set(range(1,q))-S.keys())
        k,info=test(p,q,f,143,True,True)
        assert t in S and holes
        check(p,q,f,V,*S[t],t)
        print('dense p q f H C t missing first cut class',p,q,f,H,C,t,holes,k)

def controls():
    C=Counter();ex={}
    for p in primerange(73,50001):
        if p%24!=1:continue
        for q in range(3,56,4):
            for f in (2,6):
                kind,info=test(p,q,f,55,True,True)
                C[kind]+=1
                ex.setdefault(kind,(p,q,f,info))
    print('trimmed small branches',sorted(C.items()))
    print('examples',sorted(ex.items()))
    assert C['miss'] and C['prime'] and C['whole']

def compare():
    with open('big.check') as fp:P=[int(line.split()[0]) for line in fp]
    for K in [55,95,143]:
        counts=Counter()
        for p in P:
            for unit in [False,True]:
                old,new=False,False
                for q in range(3,K+1,4):
                    for f in (2,6):
                        V,B,H,C=blocks(p,q,f,K,unit)
                        T=goals(q,V,f)
                        a=cut(V//B,q,forbidden(q,B,T),1)
                        b=cut(C,q,forbidden(q,H,T),1)
                        assert not a or b
                        if b and not new:check(p,q,f,V,*b)
                        if b and not a:counts[unit,'new branches']+=1
                        old|=bool(a)
                        new|=bool(b)
                counts[unit,'old']+=old
                counts[unit,'new']+=new
        print('K',K,'plain, trimmed (old, new, extra branches)',*[counts[u,s] for u in [False,True] for s in ('old','new','new branches')])
        assert counts[False,'old']=={55:206,95:328,143:333}[K]
if __name__=='__main__':
    six()
    controls()
    compare()
