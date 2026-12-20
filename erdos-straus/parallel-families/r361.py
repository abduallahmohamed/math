"""Finite residue proof and independent divisor checks for r361.md."""
import json
import os
import sys
from collections import Counter
from pathlib import Path
from sympy import divisors, isprime

ROWS = [(11, 3, False), (11, 3, True), (23, 6, False),
        (23, 6, True), (31, 14, False), (19, 5, False)]

def patterns(q, g, second):
    # C records all divisors of W² modulo q, w records W modulo q.
    assert (361*q+1 if second else 361+q) % (4*g) == 0 and 210 % g == 0
    C = {int(h)%q for h in divisors(g*g)}
    assert all(pow(x, q//2, q) == 1 for x in C)
    out = set()
    def append(prefix, C, w, r):
        D = {x*pow(r,i,q)%q for x in C for i in (0,1,2)}
        v = w*r%q
        if -pow(4,-1,q)%q in D or (not second and -v%q in D):
            return
        t = tuple(sorted(prefix+(r,)))
        assert len(t) <= 6, (q, t)
        if t in out:
            return
        out.add(t)
        for s in range(2,q):
            append(t,D,v,s)
    for r in range(2,q):
        if pow(r,q//2,q) == q-1:
            append((),C,g,r)
    return out

def run():
    for q,g,second in ROWS:
        A=patterns(q,g,second)
        print('M' if second else 'N',q,dict(sorted(Counter(map(len,A)).items())))
        if q==19:
            assert len(A)==57
            assert [t for t in A if len(t)==6]==[(2,2,2,10,10,10)]
        else:
            assert A=={11:{(2,),(6,),(2,6)},23:{(5,),(14,),(5,14)},
                       31:{(6,),(6,6)}}[q]
    src=Path(__file__).resolve().parents[1]/'research-2026-12-15'
    sys.path.insert(0,str(src))
    os.chdir(src)
    data=json.loads(Path("six_progress.json").read_text())
    initial=lost=at31=both=0
    for x in data["base"]["361"]:
        def allowed(q):
            return set.intersection(*(set(data["mixed"][str(q)][str(t)]["361"][str(x%t)])
                                      for t in (11,13,17,19)))
        a,b=allowed(23),allowed(31)
        w=len(allowed(47))*len(allowed(59))
        r=len(a & {5,14})
        t=int(26 in b)
        na=len(a)-r if x%16==9 or x%9==4 else len(a)
        nb=len(b)-t if x%16==1 else len(b)
        initial+=w*len(a)*len(b)
        both+=w*r*t
        lost+=w*(len(a)*len(b)-na*nb)
        if x%16==9:
            at31+=w*na*t
    assert (initial,both,lost,at31)==(1684519270,885744,51781243,34450400)
    print("lifted remaining",((initial-lost)*7-at31)*8*19)
    from six_certificate import solve, check
    for p,f,Q,expected in [(20724001,31,143,{'N31','M11'}),
                           (151761481,19,95,{'N19'}),(3542727241,39,3659,set())]:
        assert p%840==361 and isprime(p) and solve(p) is None
        if p==20724001:
            assert all(pow(p,q//2,q)==1 for q in [11,13,17,19,23,31,47,59])
        hits=set()
        for q,g,second in ROWS:
            W=(p*q+1 if second else p+q)//4
            if any((4*h+1)%q==0 or (not second and (h+W)%q==0)
                   for h in divisors(W*W)):
                hits.add(('M' if second else 'N')+str(q))
        assert hits==expected, (p,hits)
        print(p,sorted(hits),check(p,f,Q))

if __name__=='__main__':
    run()
