"""Stage-2 filters: for each prime q (not dividing G_7) the set of residues n mod q that are solved for EVERY n = 1 (mod 24),
using family entries with modulus q*d, d | 24 (the entry's residue must be = 1 mod gcd(modulus,24))."""
import json, sys
from math import gcd
from sympy import primerange
from families import tested_entries, triple
QMAX=int(sys.argv[1]) if len(sys.argv)>1 else 400
out={}
for q in primerange(29,QMAX):
    sol={}
    for d in (1,2,3,4,6,8,12,24):
        m=q*d
        for s,(f,par) in tested_entries(m).items():
            if s%gcd(m,24)==1%gcd(m,24) and s%q not in sol:
                sol[s%q]=(m,s,f,par)
    # independent re-check of each claimed class: an n = 1 mod 24 in the class really gets an exact triple
    for c,(m,s,f,par) in sol.items():
        n=next(x for x in range(s+m*10**6,s+m*(10**6+30),m) if x%24==1); assert n%q==c; triple(n,f,par)
    out[q]={str(c):[m,s,f,list(par)] for c,v in sol.items() for m,s,f,par in [v]}
    nonres=set(range(1,q))-{x*x%q for x in range(1,q)}
    print(f"q={q:3}: solved residues {len(sol):3}/{q} = {len(sol)/q:.2f}   non-squares solved {len(nonres&set(sol))}/{len(nonres)}   squares solved {len(set(sol)-nonres-{0})}",flush=True)
json.dump(out,open("stage2.json","w"))
