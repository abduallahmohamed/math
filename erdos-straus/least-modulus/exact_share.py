"""Exact natural density, among primes p = 1 (mod 24), of those with key(p) > K   (K <= 120).
key(p) = least modulus m such that p mod m is a residue solved by an identity family F1..F7 of modulus exactly m.
By the prime number theorem for arithmetic progressions, primes are equidistributed over the invertible residues mod L
(L = lcm of 24 and all moduli <= K), so the density is
    #{u in (Z/L)*, u = 1 mod 24, u mod m not in S_m for all m <= K} / #{u in (Z/L)*, u = 1 mod 24}.
L is far too large to enumerate, but for K <= 120 every modulus is  m = c * q^e  with c built from 2,3,5,7 and at most one
prime q >= 11 (e = 1), so given u mod CORE the conditions at different q are independent:
    density = (1/#core) * sum over core residues c that pass all core-only moduli of  prod_q allowed_q(c)/(q-1).
Everything is exact (Fractions)."""
import sys, json
from math import gcd, lcm
from fractions import Fraction
from sympy import factorint
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "research-2026-12-13"))
import families
K=int(sys.argv[1]); assert K<=120
S={}
for m in range(3,K+1):
    s={r for r,(f,par) in families.tested_entries(m).items() if f!=0}
    if s: S[m]=s
core_m=[]; byq={}
for m in S:
    fac=factorint(m); big=[p for p in fac if p>=11]
    if not big: core_m.append(m)
    else:
        assert len(big)==1 and fac[big[0]]==1; byq.setdefault(big[0],[]).append(m)
CORE=24
for m in S:
    c=m
    for p in [p for p in factorint(m) if p>=11]: c//=p
    CORE=lcm(CORE,c)
print('K',K,'moduli',len(S),'core modulus',CORE,'large primes',sorted(byq))
units=[c for c in range(1,CORE,24) if gcd(c,CORE)==1]
# allowed_q depends only on c mod J_q
tab={}
for q,ms in byq.items():
    J=1
    for m in ms: J=lcm(J,m//q)
    t={}
    for cj in range(J):
        ok=0
        for x in range(1,q):
            bad=False
            for m in ms:
                j=m//q
                # residue mod m determined by (cj mod j, x mod q)
                r=(cj%j + j*((x-cj%j)*pow(j,-1,q)%q))%m
                if r in S[m]: bad=True; break
            ok+=not bad
        t[cj]=ok
    tab[q]=(J,t)
tot=Fraction(0); passed=0
for c in units:
    if any(c%m in S[m] for m in core_m): continue
    passed+=1; w=Fraction(1)
    for q,(J,t) in tab.items(): w*=Fraction(t[c%J],q-1)
    tot+=w
dens=tot/len(units)
print('core residues',len(units),'pass core-only moduli',passed)
print('exact density of primes = 1 (mod 24) with key >',K,':',dens.numerator,'/',dens.denominator)
print('decimal: %.8f %%'%(100*float(dens)))
json.dump(dict(K=K,num=str(dens.numerator),den=str(dens.denominator),value=float(dens)),open('exact_share_%d.json'%K,'w'))
