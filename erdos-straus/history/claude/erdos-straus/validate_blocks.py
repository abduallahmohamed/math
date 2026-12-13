"""Permanent tests added after the independent review.
 E. table files equal their logged entries bit for bit (masks.bin vs stage2_entries.json, generic.bin vs generic_entries.json)
 F. engine built with tiny blocks (64 k per block) on an UNALIGNED range of several thousand k: many block boundaries,
    pattern wrap-around and a partial last word; all counters must equal a pure-Python recomputation
 G. the production binary (2^24 k per block) must give the same counters as the tiny-block binary on that range"""
import numpy as np, json, struct, subprocess
from math import isqrt
G,NR=struct.unpack('<QQ',open('tables/R.bin','rb').read(16)); R=np.fromfile('tables/R.bin',dtype=np.uint64,offset=16).astype(np.int64)
raw=open('tables/masks.bin','rb').read(); P=struct.unpack('<Q',raw[:8])[0]; Q=[int(x) for x in np.frombuffer(raw,dtype=np.uint64,count=P,offset=8)]
NW=[(q+63)//64 for q in Q]; OFF=np.cumsum([0]+NW); MASK=np.frombuffer(raw,dtype=np.uint64,offset=8+8*P).reshape(NR,int(OFF[-1]))
ENT=json.load(open('tables/stage2_entries.json'))['entries']; bad=0
for i,q in enumerate(Q):
    M=np.zeros((NR,q),bool)
    for m,s,f,par in ENT[str(q)]:
        d=m//q; M[np.nonzero(R%d==s%d)[0],s%q]=True
    W=np.zeros((NR,NW[i]),np.uint64)
    for c in range(q): W[:,c//64]|=(M[:,c].astype(np.uint64)<<np.uint64(c%64))
    bad+=int((W!=MASK[:,OFF[i]:OFF[i+1]]).sum())
graw=open('tables/generic.bin','rb').read(); ng=struct.unpack('<Q',graw[:8])[0]; GENT=json.load(open('tables/generic_entries.json')); o=8; gbad=0; GEN=[]
for _ in range(ng):
    q=struct.unpack('<Q',graw[o:o+8])[0]; b=np.frombuffer(graw,dtype=np.uint8,count=q,offset=o+8); o+=8+q; GEN.append((q,b))
    want=np.zeros(q,np.uint8); want[[int(c) for c in GENT[str(q)]]]=1; gbad+=int((want!=b).sum())
print(f"E. mask words differing from logged entries: {bad}; generic table bytes differing: {gbad}"); assert bad==0 and gbad==0
k0=10**17//G+12345; nk=3001; lo=k0*G+987654321; hi=(k0+nk)*G-123456789          # unaligned at both ends
def run(binary): return json.loads(subprocess.run([binary,str(lo),str(hi),'2','val_f'],capture_output=True,text=True,check=True).stdout)
e6=run('./es_engine_kb6'); e24=run('./es_engine')
keys=('candidates','alive_after_bit_sieve','alive_after_stage2','squares','killed_by_generic')
cnt=dict.fromkeys(keys,0); left=0; PA=12
for a in range(0,NR,8192):
    r=R[a:a+8192]; n=r[:,None]+(lo//G+np.arange(nk+2,dtype=np.int64))[None,:]*G; ri=np.repeat(np.arange(a,a+len(r)),nk+2).reshape(n.shape)
    ok=(n>=lo)&(n<=hi); cnt['candidates']+=int(ok.sum()); alive=ok.copy()
    for i,q in enumerate(Q):
        idx=np.nonzero(alive); c=n[idx]%q; w=MASK[ri[idx],int(OFF[i])+c//64]; alive[idx]=((w>>(c%64).astype(np.uint64))&np.uint64(1))==0
        if i==PA-1: cnt['alive_after_bit_sieve']+=int(alive.sum())
    cnt['alive_after_stage2']+=int(alive.sum())
    for x in n[alive]:
        x=int(x)
        if isqrt(x)**2==x: cnt['squares']+=1
        elif any(b[x%q] for q,b in GEN): cnt['killed_by_generic']+=1
        else: left+=1
print("F. python:",cnt,"left for search",left); print("   tiny-block engine:",{k:e6[k] for k in keys},"certified+unresolved",e6['certified']+e6['unresolved'])
assert all(cnt[k]==e6[k] for k in keys) and left==e6['certified']+e6['unresolved'] and e6['unresolved']==0
print("G. production engine equals tiny-block engine:",all(e6[k]==e24[k] for k in keys+('certified','unresolved'))); assert all(e6[k]==e24[k] for k in keys+('certified','unresolved'))
print("ALL BLOCK TESTS PASSED")
