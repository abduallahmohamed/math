"""Which growth law fits the largest key needed by primes p = 1 (mod 24)?
Input: pscan_1e11.blocks = per block of n (fixed width), (max depth, prime attaining it).
Method: within a narrow window of n, block maxima follow a Gumbel law if the depth tail is
exponential with scale lam(n). Gumbel scale = std*sqrt(6)/pi, location = mean - 0.5772*scale.
Then record up to N ~ lam(N) * ln(number of primes up to N) (+ offset)."""
import numpy as np, json, sys
BLKW = int(sys.argv[1])            # block width in n
d = np.loadtxt('pscan_1e11.blocks', dtype=np.int64)
mx, arg = d[:,0], d[:,1]
nb = len(mx); mid = (np.arange(nb)+0.5)*BLKW
ok = mx > 0
edges = np.logspace(8, 11, 13)      # quarter-decade windows 1e8..1e11
rows=[]
rng=np.random.default_rng(1)
for lo,hi in zip(edges[:-1],edges[1:]):
    m = ok & (mid>=lo) & (mid<hi); x = mx[m].astype(float)
    if len(x)<30: continue
    n0 = np.sqrt(lo*hi); L=np.log(n0)
    primes_per_block = BLKW/(8*L)          # density of primes = 1 mod 24
    sc = x.std(ddof=1)*np.sqrt(6)/np.pi
    bs=[ (lambda y: y.std(ddof=1)*np.sqrt(6)/np.pi)(rng.choice(x,len(x))) for _ in range(400)]
    loc = x.mean()-0.5772*sc
    # exponential tail  P(d>t) ~ c*exp(-t/lam):  loc = lam*ln(c*m)
    rows.append(dict(n=n0, lnn=L, blocks=len(x), mean_max=x.mean(), lam=sc, lam_se=float(np.std(bs)),
                     loc=loc, m=primes_per_block, loc_over_lam=loc/sc))
for r in rows: print({k:(round(v,3) if isinstance(v,float) else v) for k,v in r.items()})
L=np.array([r['lnn'] for r in rows]); lam=np.array([r['lam'] for r in rows]); se=np.array([r['lam_se'] for r in rows])
w=lam/se   # weights for log fit
a,b=np.polyfit(np.log(L),np.log(lam),1,w=w)
# bootstrap a
bsa=[]
for _ in range(2000):
    l2=lam+rng.normal(0,se); bsa.append(np.polyfit(np.log(L),np.log(l2),1,w=w)[0])
print('tail scale lam ~ (ln n)^a :  a = %.2f  (95%%: %.2f .. %.2f)'%(a,*np.percentile(bsa,[2.5,97.5])))
mm=np.array([r['mean_max'] for r in rows])
a2,b2=np.polyfit(np.log(L),np.log(mm),1); print('mean block max ~ (ln n)^%.2f (block width fixed, so includes prime-density drift)'%a2)
# direct record fit
run=np.maximum.accumulate(mx); N=(np.arange(nb)+1)*BLKW
pts=[(float(N[i]),int(run[i])) for i in range(nb) if i==0 or run[i]>run[i-1]]
pts=[p for p in pts if p[0]>=1e6]
LN=np.log([p[0] for p in pts]); R=np.array([p[1] for p in pts],float)
k,c=np.polyfit(np.log(LN),np.log(R),1); print('records (n=%d) ~ (ln N)^%.2f'%(len(pts),k))
def resid(pred): return float(np.sqrt(np.mean((np.log(R)-np.log(pred))**2)))
out={}
for name,X in [('c*lnN',LN),('c*lnN^2',LN**2),('c*lnN^3',LN**3),('c*lnN^4',LN**4)]:
    cc=np.exp(np.mean(np.log(R)-np.log(X))); out[name]=(round(cc,4),round(resid(cc*X),3))
A=np.vstack([LN,np.ones_like(LN)]).T; s,i0=np.linalg.lstsq(A,R,rcond=None)[0]
out['a*lnN+b']=((round(s,1),round(i0,1)),round(resid(np.clip(s*LN+i0,1,None)),3))
A=np.vstack([LN**2,LN,np.ones_like(LN)]).T; q=np.linalg.lstsq(A,R,rcond=None)[0]
print('fits (constant, log-rms error; lower=better):',out)
# extrapolate each to 1e18 survivor record 10266 (a lower bound on true record there)
L18=np.log(3.75e18)
print('predict record at 3.75e18 (observed >= 10266):',
      {k:(round(v[0]*L18**p) ) for (k,v),p in zip(list(out.items())[:4],[1,2,3,4])},
      'affine:',round(s*L18+i0), 'free power:',round(np.exp(c)*L18**k))
json.dump(dict(rows=rows,a=a,records=pts,fits=out),open('growth_law.json','w'),indent=1,default=float)
