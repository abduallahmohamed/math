from six_sieve import formulas
from pathlib import Path
from math import gcd
from collections import defaultdict
M=82162080*5
starts=[int(x)+j*82162080 for x in Path('paired_starts.txt').read_text().split() for j in range(5)]
C={}
H=defaultdict(dict)
for m,r,w in formulas(M,M):
    if gcd(r,m)!=1 or (r-1)%gcd(24,m):continue
    if m not in C:
        D=defaultdict(list)
        for p in starts:D[p%m].append(p)
        C[m]=D
    for p in C[m].get(r,[]):H[p].setdefault(w[0],w)
assert len(set(starts))==55 and len(H)==33
for p in sorted(starts):
    assert (p in H)==(p%25 in (6,11,21))
    print(p,p%25,sorted(H.get(p,{})))
