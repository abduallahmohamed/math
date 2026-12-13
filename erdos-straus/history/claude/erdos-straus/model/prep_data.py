"""Assemble the training table.
 rows   : slice A (random n = 1 mod 24), slice B (stage-1 survivors), slice C (final survivors) from 10^17..10^18,
          plus slice D = final survivors of the next decade (10^18 .. as far as the run has got) used ONLY for testing.
 tokens : n mod 16 and n mod q for the first 64 odd primes (3..313)      -> uint16, one column per modulus
 target : log(depth), depth = smallest A+B of a family-1 certificate
 splits : 0 train | 1 random held-out | 2 held-out combinations (pairs (n mod 29, n mod 31) never seen in training) | 3 next decade"""
import numpy as np, json, glob, zlib
from sympy import primerange
MODS=[16]+list(primerange(3,400))[:64]
def load(f): return np.genfromtxt(f,delimiter=',',names=True,dtype=None,encoding=None)
parts=[]
for sl,f in enumerate(('dataset/A_random.csv','dataset/B_stage1.csv','dataset/C_final.csv')):
    d=load(f); parts.append((d['n'].astype(np.uint64),d['smin'].astype(np.int64),np.full(len(d),sl),d['in_R'].astype(np.int8),d['kill2'].astype(np.int16)))
L=sorted((r for r in (json.loads(l) for l in open('run/log.jsonl')) if r['Nlo']>10**18),key=lambda r:r['Nlo'])
nn=[];ss=[]
for r in L:
    for l in open(f"run/w_{r['Nlo']}.cert"):
        t=l.split()
        if t[0]=='C' and t[2]=='1': nn.append(int(t[1])); ss.append(int(t[3])+int(t[4]))
parts.append((np.array(nn,dtype=np.uint64),np.array(ss,dtype=np.int64),np.full(len(nn),3),np.ones(len(nn),np.int8),np.full(len(nn),-1,np.int16)))
n=np.concatenate([p[0] for p in parts]); depth=np.concatenate([p[1] for p in parts]); sl=np.concatenate([p[2] for p in parts]); inR=np.concatenate([p[3] for p in parts]); k2=np.concatenate([p[4] for p in parts])
ok=depth>0; n,depth,sl,inR,k2=n[ok],depth[ok],sl[ok],inR[ok],k2[ok]
tok=np.stack([(n%np.uint64(m)).astype(np.uint16) for m in MODS],1)
rng=np.random.default_rng(1); u=rng.random(len(n)); combo=(tok[:,MODS.index(29)].astype(np.int64)*31+tok[:,MODS.index(31)])
held=np.array([zlib.crc32(int(c).to_bytes(4,'little'))%10==0 for c in range(29*31)])[combo]
split=np.where(sl==3,3,np.where(held,2,np.where(u<0.1,1,0)))
np.savez_compressed('model/data.npz',n=n,tok=tok,y=np.log(depth).astype(np.float32),depth=depth,slice=sl,in_R=inR,kill2=k2,split=split,mods=np.array(MODS))
for s,nm in enumerate(("train","random held-out","held-out combos","next decade")):
    m=split==s; print(f"{nm:16} rows {int(m.sum()):7}  by slice A/B/C/D: {[int((m&(sl==i)).sum()) for i in range(4)]}")
print("tokens per row:",tok.shape[1],"| vocabulary:",int(sum(MODS)))
