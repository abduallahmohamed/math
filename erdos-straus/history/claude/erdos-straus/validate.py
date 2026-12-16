"""Independent checks of es_engine (Python, exact integers; shares only the table files and families.py with the engine).
 A. every certificate line gives an exact decomposition (Fraction arithmetic)
 B. squares: count of perfect squares in the candidate classes inside the window == engine's 'squares'
    (a square can never be solved by a residue identity, so a square killed by the sieve would expose an unsound table or a bit-pattern bug)
 C. direct recomputation of every sieve stage on a small exact k-range, compared with the engine's counters
 D. random n killed by the sieve: find the responsible table entry and build the exact triple"""
import numpy as np, json, struct, subprocess, sys, random
from math import isqrt
from sympy import divisors
import families
G,NR=struct.unpack('<QQ',open('tables/R.bin','rb').read(16)); R=np.fromfile('tables/R.bin',dtype=np.uint64,offset=16).astype(np.int64)
raw=open('tables/masks.bin','rb').read(); P=struct.unpack('<Q',raw[:8])[0]; Q=list(np.frombuffer(raw,dtype=np.uint64,count=P,offset=8).astype(int))
NW=[(q+63)//64 for q in Q]; OFF=np.cumsum([0]+NW); MASK=np.frombuffer(raw,dtype=np.uint64,offset=8+8*P).reshape(NR,int(OFF[-1]))
graw=open('tables/generic.bin','rb').read(); ng=struct.unpack('<Q',graw[:8])[0]; GEN=[]; o=8
for _ in range(ng):
    q=struct.unpack('<Q',graw[o:o+8])[0]; GEN.append((q,np.frombuffer(graw,dtype=np.uint8,count=q,offset=o+8))); o+=8+q
ENT=json.load(open('tables/stage2_entries.json'))['entries']; GENT=json.load(open('tables/generic_entries.json'))
def solved_bit(ri,i,c): c=int(c); return (int(MASK[int(ri),int(OFF[i])+c//64])>>(c%64))&1
prefix,Nlo,Nhi=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); stats=json.load(open(prefix+'.json'))
# A
certs=[l.split() for l in open(prefix+'.cert')]; bad=0
for c in certs:
    if c[0]=='C': families.triple(int(c[1]),int(c[2]),tuple(map(int,c[3:6])))
    else: bad+=1
print(f"A. certificates: {len(certs)-bad} verified exactly, unresolved lines: {bad}")
# B
s=np.arange(isqrt(Nlo-1)+1,isqrt(Nhi)+1,dtype=np.int64); res=(s%G)*(s%G)%G        # s^2 mod G  (fits: G < 2^30)
inR=np.isin(res,R); free=np.ones(len(s),bool)
for q in Q: free&=(s%q!=0)          # a square divisible by a stage-2 prime q is legitimately solved (n = 0 mod q)
cnt=int((inR&free).sum()); print(f"B. squares in candidate classes: {int(inR.sum())}; of these not divisible by a stage-2 prime: python {cnt}  engine {stats['squares']}  match: {cnt==stats['squares']}")
# C
k0=stats['k0']+5; nk=64; lo=k0*G; hi=(k0+nk)*G-1
e=json.loads(subprocess.run(['./es_engine',str(lo),str(hi),'1','val_c'],capture_output=True,text=True,check=True).stdout)
n=(R[:,None]+(k0+np.arange(nk,dtype=np.int64))[None,:]*G); ri=np.repeat(np.arange(NR),nk).reshape(NR,nk)
alive=np.ones(n.shape,bool); PA=12
def stage(i):
    q=Q[i]; c=n%q; w=MASK[ri,OFF[i]+c//64]; return ((w>>(c%64).astype(np.uint64))&np.uint64(1)).astype(bool)
for i in range(PA): alive&=~stage(i)
aA=int(alive.sum())
for i in range(PA,P): alive&=~stage(i)
aB=int(alive.sum()); nn=n[alive]; sq=np.array([isqrt(int(x))**2==int(x) for x in nn]); rest=nn[~sq]; g=np.zeros(len(rest),bool)
for q,b in GEN: g|=b[rest%q].astype(bool)
print(f"C. k-range of {nk}: candidates {n.size} | after dense primes: python {aA} engine {e['alive_after_bit_sieve']} | after stage 2: python {aB} engine {e['alive_after_stage2']} | squares: python {int(sq.sum())} engine {e['squares']} | generic kills: python {int(g.sum())} engine {e['killed_by_generic']} | left for search: python {int((~g).sum())} engine {e['certified']+e['unresolved']}")
print("   all counters equal:",(n.size,aA,aB,int(sq.sum()),int(g.sum()),int((~g).sum()))==(e['candidates'],e['alive_after_bit_sieve'],e['alive_after_stage2'],e['squares'],e['killed_by_generic'],e['certified']+e['unresolved']))
# D
random.seed(7); ok=0; tried=0; byst={'stage2':0,'generic':0}
flat_n=n.ravel(); flat_r=ri.ravel(); idx=random.sample(range(flat_n.size),3000)
for j in idx:
    x=int(flat_n[j]); r=int(flat_r[j]); hit=None
    for i,q in enumerate(Q):
        if solved_bit(r,i,x%int(q)):
            for m,s,f,par in ENT[str(q)]:
                if x%m==s: hit=('stage2',f,tuple(par)); break
            assert hit is not None,(x,q)
            break
    if hit is None:
        for q,b in GEN:
            if b[int(x%q)]: m,s,f,par=GENT[str(q)][str(int(x%q))]; hit=('generic',f,tuple(par)); break
    if hit is None: continue
    tried+=1; families.triple(x,hit[1],hit[2]); ok+=1; byst[hit[0]]+=1
print(f"D. random sieve-killed candidates: {tried} sampled, {ok} rebuilt as exact triples from the responsible table entry {byst}")
