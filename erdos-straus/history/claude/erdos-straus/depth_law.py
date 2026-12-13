"""Stress test of a 'bounded depth' conjecture.  Part 1: the shape of the depth tail on real data.
 a. tail of depth among the 441,482 real hard cases: is P(depth > s) exponential in s?  scale lambda with bootstrap interval
 b. same tail at each sieve level: numbers surviving stage 1 plus the first j stage-2 primes (slice B), up to full hard cases
 c. record growth: running maximum of depth as hard cases accumulate (in order of n) versus lambda * ln(count)"""
import numpy as np, glob, json
rng=np.random.default_rng(0)
def certs(pattern):
    n=[];s=[]
    for f in glob.glob(pattern):
        for l in open(f):
            t=l.split()
            if t[0]=='C': n.append(int(t[1])); s.append(int(t[3])+int(t[4]) if t[2]=='1' else 0)
    return np.array(n,dtype=object),np.array(s)
C=np.genfromtxt('dataset/C_final.csv',delimiter=',',names=True,dtype=None,encoding=None)
n1=np.array([int(x) for x in C['n']],dtype=object); d1=C['smin'].astype(np.int64)
LOG=[json.loads(l) for l in open('run/log.jsonl')]      # only complete, logged windows (an interrupted window leaves a partial file)
parts=[certs(f"run/w_{r['Nlo']}.cert") for r in LOG if r['Nlo']>=10**18]; n2=np.concatenate([p[0] for p in parts]); d2=np.concatenate([p[1] for p in parts])
n=np.concatenate([n1,n2]); d=np.concatenate([d1,d2]); o=np.argsort(n); n,d=n[o],d[o]; N=len(d)
print(f"real hard cases: {N} (10^17 .. 3.75x10^18), depth median {int(np.median(d))}, max {d.max()}")
print("\na. tail:   s     share deeper than s    -ln(share)    local scale (s per unit of -ln)")
prev=None
for s in (500,1000,1500,2000,2500,3000,4000,5000,6000,7000,8000):
    p=np.mean(d>s); L=-np.log(p); loc="" if prev is None else f"{(s-prev[0])/(L-prev[1]):7.0f}"; prev=(s,L); print(f"        {s:5}      {p:.6f}          {L:6.3f}        {loc}")
def lam(x,lo=1500): t=x[x>lo]-lo; return t.mean()          # exponential scale above lo (maximum likelihood)
for lo in (1000,1500,2500,4000):
    bs=[lam(rng.choice(d,N),lo) for _ in range(200)]; print(f"   exponential scale fitted above {lo}: lambda = {lam(d,lo):6.1f}  (95% interval {np.percentile(bs,2.5):.0f}..{np.percentile(bs,97.5):.0f}),  numbers above: {int((d>lo).sum())}")
print("   by range:  10^17-10^18 lambda(>1500) = %.0f ;  10^18-3.75x10^18 lambda(>1500) = %.0f"%(lam(d1),lam(d2)))
S=json.load(open('model/scale_vs_model.json')); big=np.concatenate([r['hard']['true'] for r in S]); print("   30..1000 digit hard-type samples: lambda(>1500) = %.0f  (%d numbers above)"%(lam(big),int((big>1500).sum())))
print("\nb. tail scale by sieve level (slice B = stage-1 survivors; level j = also unsolved by the first j stage-2 primes)")
B=np.genfromtxt('dataset/B_stage1.csv',delimiter=',',names=True,dtype=None,encoding=None); k2=B['kill2']; db=B['smin'].astype(np.int64)
print("   level   numbers   share of stage-1 survivors   cost (nats)   median depth   mean excess above median = scale")
for j in (0,1,2,3,4,5,6,7,8,9):
    m=(k2>=j)|(k2<0); x=db[m]
    if m.sum()<150: break
    med=np.median(x); sc=(x[x>med]-med).mean(); print(f"   {j:3}    {int(m.sum()):7}        {m.mean():.5f}              {-np.log(m.mean()):5.2f}        {int(med):5}          {sc:7.1f}")
med=np.median(d); print(f"   full   {N:7}        (7.2e-10 of candidates)   {-np.log(107174/148607617984420):5.2f}        {int(med):5}          {(d[d>med]-med).mean():7.1f}")
print("\nc. record growth in order of n: count of hard cases seen -> running maximum depth  |  570*ln(count)")
run=np.maximum.accumulate(d)
for c in (10,100,1000,10000,100000,N): print(f"      {c:7}      {int(run[c-1]):6}        {570*np.log(c):6.0f}")
rec=np.flatnonzero(np.diff(np.concatenate([[0],run]))>0); print(f"   number of record-setting cases: {len(rec)}  (random order would give about ln N + 0.58 = {np.log(N)+0.58:.1f})")
json.dump({"lambda_1500":float(lam(d))},open('depth_law.json','w'))
