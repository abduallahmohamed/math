from research_paths import CLAUDE as src
from collections import Counter, defaultdict
from math import gcd,isqrt
from pathlib import Path
import sys
import families
N=10**8
s=bytearray(b'\1')*(N+1)
for i in range(2,isqrt(N)+1):
    if s[i]: s[i*i::i]=bytes((N-i*i)//i+1)
primes=[p for p in range(25,N+1,24) if s[p]]
del s
T={}
for m in range(3,1001):
    d=defaultdict(set)
    for r,f,a in families.entries(m):
        if f and gcd(m,r)==1 and (r-1)%gcd(m,24)==0:
            d[r].add(f)
    if d:T[m]=d
hist=Counter(next((m for m,d in T.items() if p%m in d),0) for p in primes)
old=dict(tuple(map(int,line.split())) for line in (src/'kscan_1e8.hist').read_text().splitlines())
print(len(primes),max(hist),len(hist),hist==old)
assert hist==old and 0 not in hist
for K in (30,60,68,100,200,300,600,1000):
    odd=[(m,d) for m,d in T.items() if m<=K and m%2]
    even=[(m,d) for m,d in T.items() if m<=K and m%2==0]
    left=[p for p in primes if not any(p%m in d for m,d in odd)]
    counts=Counter(tuple(sorted(set().union(*(d.get(p%m,()) for m,d in even)))) for p in left)
    assert counts[()]==sum(v for m,v in hist.items() if m>K)
    print(K,len(left),len(left)-counts[()],counts[()],min(left,default=None),{f:counts[(f,)] for f in [1,2,4,5,6,7]})
    if K==100:
        for p in left[:10]: print(p,[(m,d[p%m]) for m,d in even if p%m in d])
    primes=left
