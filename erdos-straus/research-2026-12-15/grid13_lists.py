"""Divisor lists at the two anchor labels. A state tracks all subset products."""
from math import gcd
def lists(q,total,base,forbid):
    allowed={r for r in range(1,q) if all(a*b%q not in forbid for a in base
            for b in (1,r,total*pow(r,-1,q),total))}
    repeat={r for r in allowed if all(pow(r,j,q) in allowed for j in range(1,q))}
    def walk(start,prod,B,L):
        if prod==total:yield L
        for r in sorted(allowed):
            if r<start or (r in repeat and r in L):continue
            C=B|{b*r%q for b in B}
            if C<=allowed:yield from walk(r,prod*r%q,C,L+(r,))
    assert repeat<={1,q-1}
    return list(walk(2,1,{1},()))
for a in [1,3,4,5,9]:
    L=lists(11,a*pow(156,-1,11)%11,[1,3],{2,4})
    def hit(row):
        B={1}
        for r in row:B|={b*r%11 for b in B}
        return 9 in B
    print('p mod 11, lists (10 reduced mod two), t=3 successes',a,L,[z for z in L if hit(z)])
L=lists(19,pow(260,-1,19)%19,[1,5],{18,16,6})
print('Q=19 lists',L)
assert len(L)==10
