"""Stage-1 residue sieve: R_i = residues r mod G_i (r = 1 mod 24) NOT solved by any family entry whose modulus divides G_i."""
import numpy as np, sys, time, json
from sympy import divisors
from families import tested_entries, triple
PR=[5,7,11,13,17,19,23,29]; K=int(sys.argv[1]) if len(sys.argv)>1 else 7
# classes mod 24 other than 1 must be solved by table entries (primes only need residues coprime to 24)
cov={}
for m in (3,4,8,12,24):
    for s,(f,par) in tested_entries(m).items(): cov.setdefault((m,s),(f,par))
for r in (5,7,11,13,17,19,23):
    hit=[(m,s) for (m,s) in cov if r%m==s]; assert hit,r
    triple(r+24*1000,*cov[hit[0]])
print("residues 5,7,11,13,17,19,23 mod 24: all covered by table entries (checked with explicit triples)")
G=24; R=np.array([1],dtype=np.int64); seen=set(divisors(24)); t0=time.time()
SALEZ={1:2,2:6,3:34,4:192,5:1507,6:13380,7:147348}
for i,q in enumerate(PR[:K],1):
    Gn=G*q; cand=(R[:,None]+G*np.arange(q,dtype=np.int64)[None,:]).ravel(); alive=np.ones(cand.size,bool); nf=0
    for d in divisors(Gn):
        if d in seen: continue
        seen.add(d)
        S=sorted(tested_entries(d))
        if not S: continue
        lut=np.zeros(d,bool); lut[S]=True; nf+=1
        idx=np.nonzero(alive)[0]; alive[idx[lut[cand[idx]%d]]]=False
    G=Gn; R=np.sort(cand[alive])
    print(f"i={i} q={q:2} G={G:>12} |R|={len(R):>9}  (Salez: {SALEZ.get(i,'-')})  density 1/{G/len(R):.0f}  new moduli with entries: {nf}  [{time.time()-t0:.0f}s]",flush=True)
np.save(f"R_{K}.npy",R); json.dump({"G":G,"K":K,"count":int(len(R))},open(f"R_{K}.json","w"))
print("squares in R (expected: every square class survives):", int(sum(1 for r in R[:2000] if int(r**0.5)**2==r)),"of first 2000")
