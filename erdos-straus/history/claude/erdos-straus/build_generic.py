"""Stage-3 'generic' filters: primes q > the stage-2 primes, residues n mod q solved for EVERY n = 1 (mod 24)
(family entries of modulus q*d, d | 24).  tables/generic.bin: u64 count, then per prime: u64 q, q bytes (1 = solved)."""
import json, struct, sys
from math import gcd
from sympy import primerange
from families import tested_entries, triple
lo,hi=int(sys.argv[1]),int(sys.argv[2]); out=[]; log={}
for q in primerange(lo,hi):
    sol={}
    for d in (1,2,3,4,6,8,12,24):
        m=q*d
        for s,(f,par) in tested_entries(m).items():
            if s%gcd(m,24)==1%gcd(m,24) and s%q not in sol: sol[s%q]=[m,s,f,list(par)]
    for c,(m,s,f,par) in sol.items():
        n=next(x for x in range(s+m*10**9,s+m*(10**9+30),m) if x%24==1); assert n%q==c; triple(n,f,tuple(par))
    b=bytearray(q)
    for c in sol: b[c]=1
    out.append((q,bytes(b))); log[q]=sol
with open('tables/generic.bin','wb') as f:
    f.write(struct.pack('<Q',len(out)))
    for q,b in out: f.write(struct.pack('<Q',q)); f.write(b)
json.dump({str(q):{str(c):v for c,v in d.items()} for q,d in log.items()},open('tables/generic_entries.json','w'))
import numpy as np
fr=[sum(b)/q for q,b in out]; print(len(out),"primes",out[0][0],"..",out[-1][0],"| mean solved fraction %.3f"%np.mean(fr),"| survival through all ~ %.1e"%np.prod([1-x for x in fr]))
