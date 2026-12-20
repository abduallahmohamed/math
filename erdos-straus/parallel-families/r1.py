"""Run with python3 -B r1.py from any directory, with sympy installed."""
from collections import Counter
from itertools import groupby
from math import gcd, prod
from pathlib import Path
import json
import os
import sys
from sympy import divisors, factorint

source = Path(__file__).resolve().parents[1] / "research-2026-12-15"
os.chdir(source)
sys.path.insert(0, str(source))
from six_certificate import solve, check

data = json.loads(Path("six_progress.json").read_text())
recipes = {8:(228,5776,1), 10:(228,171,2), 12:(228,342,2),
           4:(456,23104,1), 24:(456,342,2)}

def count():
    for a,(b,h,i) in recipes.items():
        z = a * pow(4*b,-1,47) % 47
        assert (4*h*z**i+1)%47 == b*b%h == 0
    removed = Counter()
    remaining = 0
    for x in data["base"]["1"]:
        allowed = {q:set.intersection(*(set(data["mixed"][str(q)][str(j)]["1"][str(x%j)])
                   for j in (11,13,17,19))) for q in (23,31,47,59)}
        n = prod(len(allowed[q]) for q in (23,31,59))
        if x%19 not in (2,10):
            remaining += n * len(allowed[47]) * 8 * 7 * 19
            continue
        for r in range(x%16,128,16):
            # Two mod 361 exclusions and one mod 49 exclusion are independent.
            if any({9:x%9,64:r%64,128:r}.get(m) == (u if x%19==2 else v)
                   for _,_,m,u,v in data["fixed"]):
                continue
            for a in allowed[47]:
                if x%19 == 10 and a in recipes and (r+47)%(4*recipes[a][0]//57)==0:
                    removed[a] += 6*17*n
                else:
                    remaining += 6*17*n
    assert sum(removed.values())+remaining == data["counts"]["1"][2]
    assert sum(removed.values()) == 224363484
    print("new disjoint removals", sorted(removed.items()), "remaining",remaining)

def patterns(q,b):
    targets = {-pow(4*int(h),-1,q)%q for h in divisors(b*b)}
    choices = [x for x in range(2,q) if gcd(x,q)==1]
    def visit(pattern,D,choices):
        assert not D & targets
        yield pattern
        for i,x in enumerate(choices):
            more = D | {x*y%q for y in D} | {x*x*y%q for y in D}
            if more & targets:
                continue
            cap = q==55 and x==21 and 21 in pattern
            yield from visit(pattern+(x,),more,choices[i+int(cap):])
    return set(visit((),{1},choices))

def normalize(n,q):
    entries = sorted(int(p%q) for p,e in factorint(n).items() for _ in range(e) if p%q!=1)
    return tuple(r for r,group in groupby(entries) for k in [len(list(group))]
                 for _ in range(2-k%2 if q==55 and r==21 else k))

def verify():
    count()
    assert 4*38*17+1==47*55 and (114*17)**2%(38*17)==0
    A,B = patterns(47,114),patterns(55,266)
    assert (len(A),len(B))==(126,70)
    assert [x for x in A if len(x)>=7]==[(20,)*5+(40,)*2]
    assert max(map(len,B))==4
    assert sum(456*prod(x)%47==1 for x in A)==30
    assert sum(1064*prod(x)%55==1 for x in B)==17
    for q,S in ((47,A),(55,B)):
        print(q,"failed patterns by size",sorted(Counter(map(len,S)).items()))
    p = 10034584561
    assert solve(p,extra=False) is None
    b,h,i=recipes[p%47]
    z,r=divmod(p+47,4*b)
    assert r==0
    Q=(4*h*z**i+1)//47
    print("new progression",p,47,Q,check(p,47,Q))
    for p,want in [(4723765201,(False,False)),(1032372300961,(True,True))]:
        assert solve(p) is None and p%19==2 and p%840==1
        u,v=(47*p+1)//456,(p+55)//1064
        assert 329*v-3*u==17
        x,y=normalize(u,47),normalize(v,55)
        assert (x in A,y in B)==want
        assert tuple(all((4*h+1)%q for h in divisors(w*w))
                     for q,w in [(47,114*u),(55,266*v)])==want
        print("control",p,x,y,"misses",want)
        for f,Q in ([(95,11)] if want[0] else [(767,47),(55,448979)]):
            print(f,Q,check(p,f,Q))

if __name__=="__main__":
    verify()
