"""Scale test (step 3 of the lead hunt): does depth outrun the supply of keys as numbers grow?
Family ONE  : n = 1 (mod 16) and n = 1 (mod p) for every prime 3 <= p <= P            -> n = 1 + k*L_P
Family MIX  : same moduli, but a random nonzero SQUARE remainder for each prime p >= 5 (fixed per P), 1 mod 16 and mod 3
For P = 23, 47, 97, 179, 251, 397 the numbers have about 15 ... 170 digits.  Depth is exact (depth_big.depth)."""
import numpy as np, json, time, sys, random
from sympy import primerange
from depth_big import depth
random.seed(11); K=int(sys.argv[1]) if len(sys.argv)>1 else 120; out=[]
def crt(r1,m1,r2,m2): return (r1+m1*((r2-r1)*pow(m1,-1,m2)%m2))%(m1*m2), m1*m2
for P in (23,47,97,179,251,397,601,997,1499,1999,2999):
    pr=list(primerange(3,P+1)); L=16
    for p in pr: L*=p
    r,m=1,48
    for p in pr[1:]:
        sq=sorted({x*x%p for x in range(2,p)}-{1}); r,m=crt(r,m,random.choice(sq),p)
    r,m=crt(r,m,1,16) if m%16 else (r,m)
    for fam,base in (("ONE",1),("MIX",r%L)):
        t0=time.time(); ds=[]
        for _ in range(K):
            n=base+random.randrange(1,10**6)*L; assert n%24==1
            ds.append(depth(n))
        ds=np.array(ds); row={"P":P,"family":fam,"digits":len(str(L))+6,"lnL":float(np.log(float(L))) if L<1e300 else None,"K":K,"none_found":int((ds==0).sum()),
             "median":float(np.median(ds)),"p10":float(np.percentile(ds,10)),"p90":float(np.percentile(ds,90)),"max":int(ds.max()),"min":int(ds.min()),"depths":ds.tolist(),"seconds":round(time.time()-t0)}
        out.append(row); json.dump(out,open('scale_test.json','w'))
        print(f"P={P:3} {fam}  ~{row['digits']:3} digits  depth: min {row['min']:6}  median {row['median']:8.0f}  90% {row['p90']:8.0f}  max {row['max']:8}  none: {row['none_found']}  [{row['seconds']}s]",flush=True)
print("DONE")
