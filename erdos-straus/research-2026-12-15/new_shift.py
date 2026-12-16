"""Tests of two F1 transfers and the sharp multiplier bound at q=7."""
from math import gcd
from sympy import divisors, isprime
from all_axes import scan,reference
from minimum_three import labels
from fixed_d_axes import verify

def setting(p,r,s):
    assert isprime(p) and p%24==1 and 7*p+1==8*r*s
    assert r%28==s%28==13

def split(p,r,s):
    x,y=(r+1)//14,(s+1)//14
    for t in divisors(x):
        for u in divisors(y):
            Q=16*(x+t*u)-1
            A=8*u;B=(r*(y//u)+t)//2
            assert p+Q==4*A*B
            if (A+B)%Q==0:
                row=Q,A,B,(A+B)//Q,1
                verify(p,1,row)
                yield t,u,row

def equality(p,r,s,C):
    assert (r+7)%(4*C*C)==0 and C%7==1
    D=(r+7)//(4*C*C)
    A=(r+C)//7;k=(4*C*D+1)//7
    assert A==C*k-1 and 4*A*C*D-1==r*k
    assert 4*D*(r+7)==(7*k-1)**2
    if (1+8*s*C)%(7*k):return
    B=(1+8*s*C)//(7*k)
    row=(A+B)//C,A,B,C,D
    verify(p,1,row)
    return k,row

def audit(p,r,s):
    R=scan(p)
    assert {f:set(rows) for f,rows in R.items()}==reference(p)
    G={(f,)+row:tuple(m for m,_,_ in labels(p,(f,)+row))
       for f,rows in R.items() for row in rows}
    linked={7}
    while True:
        U=set().union(*(ms for ms in G.values() if linked.intersection(ms)))
        if U<=linked:break
        linked|=U
    retained=[row for row,ms in G.items() if any(m%r==0 or m%s==0 for m in ms)]
    print('complete',p,len(G),'retaining r or s',len(retained))
    if p==13729:assert not retained
    for row in G:
        if row[0]!=1:continue
        _,Q,X,Y,C,D=row
        for A in (X,Y):
            d=4*A*C*D-1
            for l in (r,s):
                if d%l:continue
                k=d//l
                assert 7*A!=C and 4*D*(l+7)<=(7*k-1)**2
                assert (4*D*(l+7)==(7*k-1)**2)==(7*A-C==l and 4*C*C*D==l+7)
    if p==2689:
        assert not linked.intersection(G[1,31,8,85,3,1])
        assert not linked.intersection(G[1,71,2,69,1,5])

if __name__=='__main__':
    for p,r,s in [(2689,13,181),(8929,13,601),(13729,41,293)]:
        setting(p,r,s)
        assert isprime(r) and isprime(s)
        hits=list(split(p,r,s))+list(split(p,s,r))
        assert bool(hits)==(p==2689)
        print('split',p,hits)
        narrow=[equality(p,a,b,C) for a,b in [(r,s),(s,r)]
                for C in divisors((a+7)//4) if C%7==1 and (a+7)%(4*C*C)==0]
        assert any(narrow)==(r==13)
        print('equality',p,narrow)
        audit(p,r,s)
    p,r,s=662299009,4493,128981
    setting(p,r,s)
    assert isprime(r) and isprime(s)
    assert equality(p,r,s,15)==(43,(3471,644,51421,15,5))
    print('larger equality',p,equality(p,r,s,15))
    p,r,s=489217,181,2365
    setting(p,r,s)
    row=(63,1,440,7,278)
    verify(p,1,row)
    d=4*7*278-1
    assert d==43*r and 4*278*(r+7)>(7*43-1)**2
    print('if 7A=C is allowed',p,d,4*278*(r+7),(7*43-1)**2)
