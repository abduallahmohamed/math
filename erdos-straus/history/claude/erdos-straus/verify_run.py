"""Post-run verification (independent of the C engine):
 1. every certificate line -> exact triple via families.triple (Fraction arithmetic); certificate n inside its window, = 1 mod 24
 2. no 'U' lines
 3. squares: number of s^2 in [LO,HI] lying in candidate classes and not divisible by a stage-2 prime == sum of engine 'squares'
 4. windows tile [LO,HI] exactly; candidate count == number of (r,k) with LO <= r+kG <= HI"""
import numpy as np, json, struct, glob, sys, collections
from math import isqrt
import families
_p=lambda x:int(x) if x.isdigit() else int(float(x))      # exact for plain integers (float would round above 2^53)
LO,HI=_p(sys.argv[1]),_p(sys.argv[2])
G,NR=struct.unpack('<QQ',open('tables/R.bin','rb').read(16)); R=np.fromfile('tables/R.bin',dtype=np.uint64,offset=16).astype(np.int64)
raw=open('tables/masks.bin','rb').read(); P=struct.unpack('<Q',raw[:8])[0]; Q=[int(x) for x in np.frombuffer(raw,dtype=np.uint64,count=P,offset=8)]
L=sorted((json.loads(l) for l in open('run/log.jsonl')),key=lambda r:r['Nlo']); L=[r for r in L if r['Nlo']>=LO and r['Nhi']<=HI]
assert L[0]['Nlo']==LO and L[-1]['Nhi']==HI and all(b['Nlo']==a['Nhi']+1 for a,b in zip(L,L[1:])); print("4a. windows tile the range exactly:",len(L))
exp=sum(int((HI-int(r))//G - (LO-int(r)+G-1)//G + 1) for r in R); got=sum(r['candidates'] for r in L)
print(f"4b. candidates: expected {exp}  engine {got}  match: {exp==got}"); assert exp==got, 'candidate count mismatch'
nC=nU=0; fam=collections.Counter(); maxpar=0; worst=None
for r in L:
    for l in open(f"run/w_{r['Nlo']}.cert"):
        t=l.split()
        if t[0]=='U': nU+=1; continue
        n=int(t[1]); f=int(t[2]); par=tuple(map(int,t[3:6])); assert r['Nlo']<=n<=r['Nhi'] and n%24==1
        families.triple(n,f,par); nC+=1; fam[f]+=1
        if f==1 and par[0]+par[1]>maxpar: maxpar=par[0]+par[1]; worst=(n,par)
print(f"1. certificates verified exactly: {nC} (engine says {sum(r['certified'] for r in L)}) by family {dict(fam)}")
print(f"2. unresolved lines: {nU}"); assert nU==0, 'unresolved numbers present'; assert nC==sum(r['certified'] for r in L), 'certificate count differs from engine log'
print(f"   deepest family-1 certificate: A+B = {maxpar} at n = {worst[0]} with (A,B,E) = {worst[1]}")
tot=0; s0=isqrt(LO-1)+1; s1=isqrt(HI); step=20_000_000
for a in range(s0,s1+1,step):
    s=np.arange(a,min(s1+1,a+step),dtype=np.int64); res=(s%G)*(s%G)%G; ok=np.isin(res,R)
    for q in Q: ok&=(s%q!=0)
    tot+=int(ok.sum())
print(f"3. squares: python {tot}  engine {sum(r['squares'] for r in L)}  match: {tot==sum(r['squares'] for r in L)}"); assert tot==sum(r['squares'] for r in L), 'square count mismatch'
print('ALL CHECKS PASSED')
