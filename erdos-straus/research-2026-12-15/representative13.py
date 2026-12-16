"""Filter fixed-row covers of a progression by small representatives."""
from math import gcd,isqrt,prod
from subprocess import check_output,run
from pathlib import Path
from tempfile import TemporaryDirectory
from shared13 import ff,cert
from d143 import ds
from closure_check import witness

P=19753303122001
K=17664847200
J=K//52
X=P%K

def shallow(A,d,Q):
    return any(26*min(A%L,(-A)%L)>=L for L in (d,Q))

def raw(exe,nums):
    out=check_output([exe],input=''.join(str(n)+'\n' for n in nums),text=True).splitlines()
    assert len(out)==len(nums)
    return [list(map(int,s.split())) for s in out]

proven=set()
def certify(exe,nums,parts):
    # Recursively prove all prime factors by orders, even GMP probable primes.
    assert len(nums)==len(parts)
    for n,f in zip(nums,parts):
        assert prod(f)==n and all(l>=2 for l in f)
    batch=sorted({r for f in parts for r in f}-proven)
    parents=[]
    for r in batch:
        if r<10000:
            cert(r)
            proven.add(r)
        else:parents.append(r)
    if parents:
        lower=[r-1 for r in parents]
        children=raw(exe,lower)
        certify(exe,lower,children)
        for r,fs in zip(parents,children):
            assert all(l in proven and any(pow(a,r-1,r)==1 and gcd(pow(a,(r-1)//l,r)-1,r)==1
                         for a in range(2,500)) for l in set(fs))
            proven.add(r)
    assert all(r in proven for r in batch)

def factored(exe,nums):
    parts=raw(exe,nums)
    certify(exe,nums,parts)
    for f in parts:yield ds(f)

def rows(exe,x):
    H=isqrt(x//26)
    def keep(A,C,d):
        Q,rem=divmod(52*A*A+1,d)
        if rem or 2*A>C*Q:return
        B=C*Q-A
        assert 52*A*B==x*Q+1 and d==52*A*C-x
        yield A,B,C,d,Q
    for A,D in enumerate(factored(exe,[52*a*a+1 for a in range(1,H+1)]),1):
        for d in D:
            C,s=divmod(x+d,52*A)
            if not s:yield from keep(A,C,d)
    for C,D in enumerate(factored(exe,[x*x+52*c*c for c in range(1,H+1)]),1):
        for d in D:
            if d>x:continue
            A,s=divmod(x+d,52*C)
            if not s and A>H:yield from keep(A,C,d)

def inspect(exe,x):
    data=sorted(rows(exe,x))
    assert len(data)==len(set(data))
    print('input',x,'factors',sorted(ff(x)),'sorted rows',len(data))
    needed=set()
    for a,b,c,d,q in data:
        witness(x,a,c,d,2)
        for A in (a,b):
            D=52*A*c-x
            assert D*q==52*A*A+1
            if shallow(A,D,q):
                needed.add(A//gcd(J,A))
    print('excess factors', sorted(needed))
    assert 1 not in needed
    choices={frozenset(ff(n)) for n in needed}|{frozenset([l]) for l in ff(x)}
    edges={s for s in choices if not any(t<s for t in choices)}
    print('minimal supports',sorted(tuple(sorted(s)) for s in edges),flush=True)
    return edges

def verify(exe):
    assert K==52*J and gcd(X,K)==1
    pool={frozenset()}
    singles=[]
    for i in range(3):
        edges=inspect(exe,X+i*K)
        singles.append({next(iter(s)) for s in edges if len(s)==1})
        pool={s|t for s in pool for t in edges}
        pool={s for s in pool if not any(t<s for t in pool)}
        print('minimum distinct primes through input',i,min(map(len,pool)),flush=True)
    assert singles[0].isdisjoint(singles[1])
    assert min(map(len,pool))==3
    print('illustrative minimum',min((len(s),sorted(s)) for s in pool))

if __name__=='__main__':
    with TemporaryDirectory() as wd:
        exe=str(Path(wd)/'factors')
        flags=['-I/opt/homebrew/include','-L/opt/homebrew/lib'] if Path('/opt/homebrew/include/gmp.h').exists() else []
        run(['cc','-O3','-std=c11',*flags,'wide_factors.c','-lgmp','-o',exe],check=True)
        verify(exe)
