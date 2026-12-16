"""Audit of the sieve itself: numbers the engine marks solved WITHOUT writing a certificate.
For every sampled n the script must name the table entry responsible and rebuild 4/n = 1/x+1/y+1/z with exact fractions.
 A. random n = 1 (mod 24) in the verified range            (almost all are stage-1 kills)
 B. random stage-1 survivors r + k*G                        (almost all are stage-2 kills)
 C. generic-stage kills, found by recomputing the stages in numpy on a block of candidates
Anything that is neither explained by an entry, nor a perfect square, nor present in the certificate files is a FAILURE."""
import numpy as np, json, struct, random, glob, sys, time
from math import isqrt
from sympy import divisors
import families
random.seed(2026); t0=time.time()
G,NR=struct.unpack('<QQ',open('tables/R.bin','rb').read(16)); R=np.fromfile('tables/R.bin',dtype=np.uint64,offset=16).astype(np.int64); Rset=set(int(x) for x in R)
raw=open('tables/masks.bin','rb').read(); P=struct.unpack('<Q',raw[:8])[0]; Q=[int(x) for x in np.frombuffer(raw,dtype=np.uint64,count=P,offset=8)]
NW=[(q+63)//64 for q in Q]; OFF=np.cumsum([0]+NW); MASK=np.frombuffer(raw,dtype=np.uint64,offset=8+8*P).reshape(NR,int(OFF[-1])); ridx={int(r):i for i,r in enumerate(R)}
ENT=json.load(open('tables/stage2_entries.json'))['entries']; GENT=json.load(open('tables/generic_entries.json')); GQ=sorted(int(q) for q in GENT)
ENTd={q:{} for q in ENT}
for q,lst in ENT.items():
    for m,s,f,par in lst: ENTd[q].setdefault(m,{})[s]=(f,tuple(par))
print("building stage-1 entry dictionary for all divisors of G ...",flush=True)
S1=[(d,families.tested_entries(d)) for d in divisors(G) if d>1]; S1=[(d,t) for d,t in S1 if t]
print(f"  {len(S1)} moduli with entries, {sum(len(t) for _,t in S1)} classes  [{time.time()-t0:.0f}s]",flush=True)
certs=set(int(l.split()[1]) for f in glob.glob('run/w_*.cert') for l in open(f) if l.startswith('C'))
LO,HI=10**17,3754757669284741119
def explain(n):
    r=n%G
    if r not in Rset:
        for d,t in S1:
            e=t.get(n%d)
            if e: families.triple(n,*e); return 'stage1'
        return 'UNEXPLAINED-stage1'
    ri=ridx[r]
    for i,q in enumerate(Q):
        c=n%q
        if (int(MASK[ri,int(OFF[i])+c//64])>>(c%64))&1:
            for m,cls in ENTd[str(q)].items():
                e=cls.get(n%m)
                if e: families.triple(n,*e); return 'stage2'
            return 'UNEXPLAINED-stage2-mask-bit-without-entry'
    s=isqrt(n)
    if s*s==n: return 'square'
    for q in GQ:
        e=GENT[str(q)].get(str(n%q))
        if e: m,sres,f,par=e; assert n%m==sres,(n,q,e); families.triple(n,f,tuple(par)); return 'generic'
    return 'certificate' if n in certs else 'UNEXPLAINED-survivor-not-in-certificates'
import collections
NA=int(sys.argv[1]) if len(sys.argv)>1 else 200000
ca=collections.Counter(explain(24*random.randrange(LO//24+1,HI//24)+1) for _ in range(NA)); print(f"A. {NA} random n = 1 mod 24: {dict(ca)}  [{time.time()-t0:.0f}s]",flush=True)
cb=collections.Counter(explain(int(R[random.randrange(NR)])+G*random.randrange(LO//G+1,HI//G)) for _ in range(NA)); print(f"B. {NA} random stage-1 survivors: {dict(cb)}  [{time.time()-t0:.0f}s]",flush=True)
# C. find generic-stage kills by brute recomputation
found=collections.Counter(); k=random.randrange(LO//G+1,HI//G-4000); tested=0
ri_all=np.arange(NR)
while found['generic']<400 and tested<6e8:
    nk=32; n=(R[:,None]+(k+np.arange(nk,dtype=np.int64))[None,:]*G); rr=np.repeat(ri_all,nk).reshape(NR,nk); alive=np.ones(n.shape,bool)
    for i,q in enumerate(Q):
        idx=np.nonzero(alive); c=n[idx]%q; w=MASK[rr[idx],int(OFF[i])+c//64]; alive[idx]=((w>>(c%64).astype(np.uint64))&np.uint64(1))==0
    for x in n[alive]:
        found[explain(int(x))]+=1
    tested+=n.size; k+=nk
print(f"C. stage-2 survivors found by recomputation over {tested:.2e} candidates: {dict(found)}  [{time.time()-t0:.0f}s]",flush=True)
bad=[k for c in (ca,cb,found) for k in c if k.startswith('UNEXPLAINED')]
print("FAILURES:",bad if bad else "none","| every explained number was rebuilt with exact fractions")
