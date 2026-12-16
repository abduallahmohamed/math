"""Exact table for a union of seven identity families. No sample extrapolation."""
from math import gcd,prod
from collections import Counter,defaultdict
from pathlib import Path
from functools import lru_cache
from itertools import product
import sys,json
from families import triple,_crt
from sympy import divisors,sqrt_mod
from mordell_cover import C,L,P,mask
from mordell_constant import flags

# Only reduced residues compatible with p=1 mod24 matter.
@lru_cache(None)
def div(n):return tuple(map(int,divisors(n)))
@lru_cache(None)
def roots(n,d):return tuple(map(int,sqrt_mod(n,d,all_roots=True)))
@lru_cache(None)
def catalogue(m):
    out={}
    def add(r,i,t):
        r%=m
        if gcd(r,m)>1 or (r-1)%gcd(m,24):return
        k=1 if i in (2,5,6,7) else 2 # ordinary vs. two multiples
        if (r,k) in out:return
        for p in (r,r+m):
            den=triple(p,i,t)
        out[r,k]=(i,t)
    if m%4==0:
        g=m//4
        for x in div(g):
            y=g//x
            for q in div(x+y):
                if gcd(q,m)==1:
                    add(-q,1,(x,y,q))
                    add(-pow(q,-1,m),2,(x,y,q))
            for f in div(4*x*g+1):
                add(-f,6,(x,y,f))
            for h in div(y):
                q=y//h
                if q%4!=3 or gcd(q,4*x*h)>1:continue
                w=4*x*h
                add(-4*x*x*h-q,4,(x,h,q))
                add(_crt(-q,w,-h*pow(x,-1,q),q),5,(x,h,q))
                for r in roots(-4*x*x*h%q,q):
                    add(_crt(-q,w,r,q),7,(x,h,q))
    if m%4==3:
        t=(m+1)//4
        for x in div(t):
            for y in div(t//x):
                add(-x*pow(y,-1,m),3,(x,y,t//(x*y)))
    tab=defaultdict(int)
    for r,k in out:tab[r]|=k
    return dict(tab),out

def tables(step):
    return [(m,catalogue(m)[0]) for m in div(step) if catalogue(m)[0]]
def lookup(p,T):
    k=0
    for m,V in T:
        k|=V.get(p%m,0)
        if k==3:break
    return k

def summarize():
    assert C==tuple(sorted({x*x%840 for x in range(840) if gcd(x,840)==1}))
    T=tables(L)
    ext=(23,31,47)
    E={q:tables(840*q) for q in ext}
    print('base',L,'external primes',ext,'columns neither, ordinary only, other only, both')
    report={}
    for a in C:
        counts=Counter()
        holes=[]
        report[a]={'baseMiss':holes,'extraMiss':{}}
        for p in range(a,L,840):
            if gcd(p,L)>1:continue
            k=lookup(p,T)
            if all(pow(p,r//2,r)==1 for r in P[4:]):assert k==0
            if '--compare' in sys.argv:
                # Independent check of shape II via fixed pairs and factorizations
                assert bool(k&1)==bool(mask(p) or any(flags(p))),p
            counts[k]+=1
            if not k:holes.append(p)
        report[a]['base']=[counts[i] for i in range(4)]
        print(a,'base',[counts[i] for i in range(4)])
        assert sum(counts.values())==34560
        for q in ext:
            allowed={r:lookup(_crt(a,840,r,q),E[q]) for r in range(1,q)}
            assert all(not allowed[r] for r in allowed if pow(r,q//2,q)==1)
            print(q,'nonsquare misses',[r for r,k in allowed.items() if not k and pow(r,q//2,q)!=1])
            report[a]['extraMiss'][q]=[r for r,k in allowed.items() if not k]
            new=Counter()
            for i,count in counts.items():
                for j in allowed.values():new[i|j]+=count
            counts=new
        assert sum(counts.values())==34560*prod(r-1 for r in ext)
        report[a]['combined']=[counts[i] for i in range(4)]
        print(a,'combined',[counts[i] for i in range(4)],flush=True)
    if '--save' in sys.argv:
        Path('mordell_residual.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
if __name__=='__main__':summarize()
