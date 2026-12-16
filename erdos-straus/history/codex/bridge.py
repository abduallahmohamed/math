from research_paths import CLAUDE as src
from math import gcd,lcm,prod
from fractions import Fraction
from pathlib import Path
import sys
from families import entries,triple
from sympy import factorint
S={m:{r for r,f,a in entries(m) if f and gcd(m,r)==1 and (r-1)%gcd(m,24)==0} for m in range(3,101)}
odd={m:R for m,R in S.items() if m%2 and R}
for m,R in S.items():
    if m%2: continue
    for r in R:
        if (m,r) in [(68,45),(68,65),(76,65),(76,69)]:
            assert any(f==6 and s==r for s,f,a in entries(m))
            continue
        k={20:15,28:7,40:15,44:11,52:39,56:7,60:15,76:19,80:15,84:7,88:11,92:23,100:15}[m]
        assert all(x%k in odd[k] for x in range(r,lcm(24,m,k),m) if x%24==1)
assert all(m%17 for m in odd)
# Exact conditioning on residues modulo 2,3,5,7 and their powers.
core=24
for m in odd:
    core=lcm(core,prod(q**e for q,e in factorint(m).items() if q<=7))
groups={}
for m in odd:
    q=m//gcd(core,m)
    assert q==1 or list(factorint(q).values())==[1]
    groups.setdefault(q,[]).append(m)
def density(extra):
    total=Fraction()
    count=0
    for c in range(1,core,24):
        if gcd(c,core)>1:continue
        count+=1
        if any(c%m in odd[m] for m in groups[1]):continue
        w=Fraction(1)
        for q,ms in groups.items():
            if q==1:continue
            ok=sum(1 for x in range(c,c+core*q,core) if x%q and all(x%m not in odd[m] for m in ms) and not(extra and q==19 and x%19 in (8,12)))
            w*=Fraction(ok,q-1)
        total+=w
    return total/count
base=density(False)
end=density(True)*Fraction(7,8)
assert end==Fraction(82472845,12097437696)
print('F3 miss',base,float(base),'all miss',end,'conditional rescue',1-end/base,float(1-end/base))
assert triple(73,3,(1,3,1))==triple(73,4,(1,1,7))
assert all(101%q for q in range(3,102,4))
for p in (33289,66889):
    print(p,[(m,f,a,triple(p,f,a)) for m in range(3,101) for r,f,a in entries(m) if f and p%m==r])
from sympy import primerange
for q in primerange(5,300):
    if q%12!=5 or any(t%3!=1 for t in factorint((3*q+1)//4)): continue
    assert not any(f==3 and r%3==1 for r,f,a in entries(3*q))
    assert {(-3)%(4*q),(-((4*q+1)//3))%(4*q)} <= {r for r,f,a in entries(4*q) if f==6}
    print('verified q',q)
u=71230921005555966888695260418501170518993660016078535540317745651273999539761646111560335186150266749251120218133608061019518006261477811857287203840001
assert u%24==1 and gcd(u,lcm(*range(1,533)))==1
hits=[(m,f,a) for m in range(3,533) for r,f,a in entries(m) if f and u%m==r]
assert hits==[(532,4,(1,7,19))]
triple(u,4,(1,7,19))
print('F4-only residue verified')
