"""Cross-check polynomial classifications with the existing progression formulas."""
from six_sieve import formulas
from refine_gap import L,rows,refine31,rules
from collections import defaultdict
from math import gcd
for m,P in [(L,[a for k,a in rows()]),(31*L,[p for k,a in rows() for r,p in refine31(k,a)])]:
    covered={}
    bymod={}
    for h,r,label in formulas(m,m):
        if not label[0].startswith('F2') or gcd(r,h)>1:continue
        if h not in bymod:
            table=defaultdict(list)
            for p in P:table[p%h].append(p)
            bymod[h]=table
        for p in bymod[h].get(r,[]):covered.setdefault(p,label)
    expected={p for p in P if rules(p,m)}
    assert expected==set(covered)
    print('modulus',m,'tested',len(P),'certified',len(covered),'open',len(P)-len(covered))
