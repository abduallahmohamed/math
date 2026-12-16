"""Part 2: worst-case depth.  D(N) = largest depth among ALL non-square n = 1 (mod 24) up to N (exhaustive sweep), plus the
records of the two sieved ranges and the sampled big numbers.  Candidate bounds:  K*ln(n),  K*(ln n)^2."""
import numpy as np, json, sys
from math import log
pre=sys.argv[1]; bm=[];ba=[]
for l in open(pre+'.blocks'):
    a,b=l.split(); bm.append(int(a)); ba.append(int(b))
bm=np.array(bm); ba=np.array(ba,dtype=np.int64)
run=np.maximum.accumulate(bm); rec=np.flatnonzero(np.diff(np.concatenate([[0],run]))>0)
print("record-setting numbers in the exhaustive sweep (each is deeper than every smaller n):")
print("            n        depth    depth/ln n   depth/(ln n)^2")
recs=[(int(ba[i]),int(bm[i])) for i in rec]
for n,d in recs: print(f"   {n:12}   {d:6}     {d/log(n):7.1f}      {d/log(n)**2:6.2f}")
r2=bm/np.log(np.maximum(ba,25))**2; i=int(np.argmax(r2)); print(f"\nlargest depth/(ln n)^2 over block maxima in the sweep: {r2[i]:.2f} at n = {int(ba[i])} (depth {int(bm[i])})")
extra=[(317377586237342401,9702,"sieved range, real"),(2438260132628360041,10266,"sieved range, real")]
S=json.load(open('scale_test.json')); 
for r in S:
    if r['family']=='ONE' and r['P'] in (97,397,997,2999): extra.append((None,r['max'],f"designed family, {r['digits']} digits",r['digits']*2.302585))
print("\nother extreme cases:")
for e in extra:
    ln=log(e[0]) if e[0] else e[3]; print(f"   {e[2]:32} depth {e[1]:6}   depth/ln n {e[1]/ln:7.1f}   depth/(ln n)^2 {e[1]/ln**2:7.3f}")
# growth of the record with N in the sweep
print("\nD(N) in the exhaustive sweep:      N        D(N)    D/ln N   D/(ln N)^2")
bn=25+24*65536*(np.arange(len(bm))+1)
for e in range(6,11):
    N=10**e; m=bn<=N
    if m.any(): D=int(bm[m].max()); print(f"                              1e{e:<2}    {D:6}    {D/log(N):6.1f}     {D/log(N)**2:5.2f}")
x=np.array([log(n) for n,d in recs if n>10**4]); yv=np.array([log(d) for n,d in recs if n>10**4])
if len(x)>3: a,b=np.polyfit(np.log(x),yv,1); print(f"\nfit over records: depth ~ (ln n)^{a:.2f}")
