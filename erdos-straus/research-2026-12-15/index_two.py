"""Exact inverse-index tests at one prime, cubic partition and direct cross-check."""
from subprocess import check_output
from sys import argv
from exceptional_scan import labels as first
from positive_return import parents as first_parents
from sympy import integer_nthroot
from closure_check import divs,cert,witness,five
from shared13 import pairs,triple
P=240410682961

def labels(p):
    # 2p+a=r(as+2), so ars<3p. First small variable r,s,a.
    K=int(integer_nthroot(3*p,3)[0])
    for r in range(3,K+1,2):
        if r%8 not in (3,5):continue
        for n in divs(p-r):
            if n%4!=3 or n<=r:continue
            s,e=divmod(2*n+1,r)
            if not e:yield n,r,s
    for s in range(3,K+1,2):
        if s%8 not in (3,5):continue
        for n in divs(p*s-1):
            if n%4!=3 or not s<n<p:continue
            r,e=divmod(2*n+1,s)
            if not e and r>K:yield n,r,s
    for a in range(2,K+1,2):
        for r in divs(2*p+a):
            if r<=K or r%8 not in (3,5):continue
            s,e=divmod((2*p+a)//r-2,a)
            if not e and s>K and r*s%8==7:yield (r*s-1)//2,r,s

def parents(n,r,s):
    return {(1,n-r),(n-s,1),((s-1)//2,(r-1)//2)}

def cross(p,rows):
    if len(argv)>1:
        raw=check_output([argv[1],str(p)]).decode().splitlines()
        got=[tuple(map(int,line.split())) for line in raw]
        assert sorted(got)==sorted(rows)

def scan(p):
    five(p)
    rows=[(2,n,r,s) for n,r,s in labels(p)]
    rows+=[(1,r*s-1,r,s) for r,s in first(p)]
    rows.sort()
    assert len(set(rows))==len(rows)
    cross(p,rows)
    print('prime, label counts at indices 1 and 2',p,[sum(h==j for h,*_ in rows) for j in (1,2)])
    print('labels',len(rows),rows)
    L={}
    for h,n,r,s in rows:
        assert n%4==3 and p%n==r and pow(p,-1,n)==s and pow(n,p//2,p)==p-1
        assert p//n%h==0
        b=p//n//h
        U=b*s+1
        assert p+b==r*U and pow(U,p//2,p)==p-1
        assert ((-p%U)*(-pow(p,-1,U)%U)-1)//U==b-1
        if h==2:
            assert p%(2*n)==r and pow(p,-1,2*n)==s
        if p==P and h==1:continue  # Already checked in exceptional_scan.py.
        for A,C in (parents(n,r,s) if h==2 else first_parents(r,s)):
            assert A*C<n and (p*A+C)%n==0
            L.setdefault(A*C,[]).append((n,A,C))
        L.setdefault(n,[])
    hits=[]
    count=trials=0
    for w in sorted(L):
        for A in divs(w):
            C=w//A
            count+=1
            for d in divs(p*A+C):
                trials+=1
                for f in (1,2):
                    if (d+(1 if f==1 else p))%(4*w):continue
                    Z=witness(p,A if f==2 else C,C if f==2 else A,d,f)
                    hits.append((w,A,C,d,f,L[w],Z[0]))
    print('products, splits, divisors',len(L),count,trials)
    print('hits',hits)
    return hits
def controls():
    cases=0
    for r in range(3,100,2):
        for s in range(3,100,2):
            if {r%8,s%8}!={3,5}:continue
            n=(r*s-1)//2
            actual={(A,-r*A%n) for A in range(1,n) if A*(-r*A%n)<n}
            assert actual==parents(n,r,s) and all(A*C%2==0 for A,C in actual)
            cases+=1
    for p in (73,241,769,1201,25321):
        cert(p)
        expected=[]
        for n in range(3,p,4):
            r=p%n
            s=pow(r,-1,n)
            h=(r*s-1)//n
            if h in (1,2) and pow(n,p//2,p)==p-1:expected.append((h,n,r,s))
        got=[(2,n,r,s) for n,r,s in labels(p)]
        got+=[(1,r*s-1,r,s) for r,s in first(p)]
        assert sorted(expected)==sorted(got)
        cross(p,got)
    print('parent checks and exhaustive comparisons',cases,5)

if __name__=='__main__':
    controls()
    hits=scan(P)
    assert [u[:5] for u in hits]==[(22,22,1,11573380799,2),(26,2,13,9121495,2),(26,13,2,180937815,2)]
    p=1066697424241
    assert not scan(p)
    assert (1,1954,85,136476129) in pairs(p,23,1)
    print('shift 23',triple(p,1,(1,1954,23)))
    print('a=2 exit',witness(p,1,1,107,2))
