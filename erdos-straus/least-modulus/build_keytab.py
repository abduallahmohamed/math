"""Table for the all-recipes key: for every modulus m <= M, the residues r (mod m) for which some identity family F1..F7
with modulus exactly m gives an exact solution of 4/n for all n = r (mod m) (tested_entries: checked on 3 large n).
key(n) = smallest m with n mod m in that set.  Output keytab.bin:
  u32 count; then per modulus (ascending): u32 m, then ceil(m/8) bytes bitset.   Also keytab_fam.json: m -> {r: family}."""
import sys, struct, json
from math import gcd
from multiprocessing import Pool
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "research-2026-12-13"))
import families
M=int(sys.argv[1]); NP=int(sys.argv[2])
def one(m):
    g=families.tested_entries(m)
    # keep residues that a prime n = 1 (mod 24), n > m can have: gcd(r,m)=1 and r = 1 mod gcd(m,24)
    d=gcd(m,24)
    return m,{r:f for r,(f,par) in g.items() if f!=0 and gcd(r,m)==1 and r%d==1%d}
if __name__=='__main__':
    with Pool(NP) as p: res=p.map(one,range(3,M+1),chunksize=64)
    res=[(m,s) for m,s in res if s]
    with open('keytab.bin','wb') as f:
        f.write(struct.pack('<I',len(res)))
        for m,s in res:
            b=bytearray((m+7)//8)
            for r in s: b[r>>3]|=1<<(r&7)
            f.write(struct.pack('<I',m)); f.write(b)
    json.dump({m:s for m,s in res},open('keytab_fam.json','w'))
    print('moduli with entries:',len(res),'of',M-2,' total residues:',sum(len(s) for m,s in res))
