"""Write the binary tables for the C engine.
 tables/R.bin     : u64 G, u64 count, then count residues r (u64): the n = 1 (mod 24) classes mod G left by stage 1
 tables/masks.bin : u64 P, P primes (u64), then for every r, for every prime q, ceil(q/64) words: bit c set <=> every n with
                    n = r (mod G) and n = c (mod q) is solved by a tested family entry of modulus q*d <= MLIM, d | G
 tables/stage2_entries.json : the entries themselves (modulus, residue, family, params) = the certificate behind every mask bit"""
import numpy as np, json, os, sys, time, struct
from sympy import divisors, primerange
import families
P=int(sys.argv[1]) if len(sys.argv)>1 else 32; MLIM=int(float(sys.argv[2])) if len(sys.argv)>2 else 300000
R=np.load('R_7.npy').astype(np.uint64); G=json.load(open('R_7.json'))['G']; DIV=divisors(G)
primes=list(primerange(29,1000))[:P]; os.makedirs('tables',exist_ok=True)
with open('tables/R.bin','wb') as f: f.write(struct.pack('<QQ',G,len(R))); f.write(R.tobytes())
cols=[]; ent_log={}; t0=time.time(); Ri=R.astype(np.int64)
for q in primes:
    M=np.zeros((len(R),q),bool); ents=[]
    for d in DIV:
        m=q*d
        if m>MLIM: break
        te=families.tested_entries(m)
        if not te: continue
        Rd=Ri%d
        for s,(f,par) in te.items():
            rows=np.nonzero(Rd==s%d)[0]
            if rows.size: M[rows,s%q]=True; ents.append([m,s,f,list(par)])
    ent_log[q]=ents; nw=(q+63)//64; W=np.zeros((len(R),nw),np.uint64)
    for c in range(q): W[:,c//64]|=(M[:,c].astype(np.uint64)<<np.uint64(c%64))
    cols.append(W); print(f"q={q:3} entries {len(ents):5} mean solved {M.mean():.3f} [{time.time()-t0:.0f}s]",flush=True)
with open('tables/masks.bin','wb') as f:
    f.write(struct.pack('<Q',P)); f.write(np.array(primes,np.uint64).tobytes()); f.write(np.ascontiguousarray(np.hstack(cols)).tobytes())
json.dump({"G":G,"primes":primes,"MLIM":MLIM,"entries":{str(q):v for q,v in ent_log.items()}},open('tables/stage2_entries.json','w'))
print("survival probability of a random candidate through all",P,"primes ~ %.2e"%np.prod([1-c.astype(bool).sum() for c in []] or [1]), "| wrote tables/")
