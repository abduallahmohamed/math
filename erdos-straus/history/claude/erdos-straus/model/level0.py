"""Level 0 baselines for log(depth).
 B0  global mean
 B1  what the sieve itself knows: mean by (hard class or not, which stage-2 prime solved it)
 B2  boosted trees on square-or-not bits for 64 primes
 B3  boosted trees on raw remainders (first 24 moduli as categories, rest numeric)"""
import numpy as np, time
from sklearn.ensemble import HistGradientBoostingRegressor
d=np.load('model/data.npz'); tok=d['tok'].astype(np.int32); y=d['y']; sp=d['split']; sl=d['slice']; mods=d['mods']; inR=d['in_R']; k2=d['kill2']
tr=sp==0
def r2(p,m): return 1-((y[m]-p[m])**2).sum()/((y[m]-y[m].mean())**2).sum()
def report(name,p):
    out=[f"{name:42}"]
    for s,nm in ((1,"random"),(2,"combos")): out.append(f"{nm} R2 {r2(p,sp==s):+.3f}")
    for i,nm in enumerate("ABC"): out.append(f"within {nm} {r2(p,(sp==1)&(sl==i)):+.3f}")
    out.append(f"next-decade C {r2(p,sp==3):+.3f}"); print(" | ".join(out),flush=True)
print("R2 = share of variance of log depth explained on unseen numbers (1 = perfect, 0 = no better than the group mean)\n")
report("B0 global mean",np.full(len(y),y[tr].mean()))
key=(inR.astype(np.int64)*100+(k2.astype(np.int64)+1)); p=np.zeros(len(y)); 
for k in np.unique(key): p[key==k]=y[tr&(key==k)].mean() if (tr&(key==k)).any() else y[tr].mean()
report("B1 sieve lookup (stage that solved it)",p)
qr=np.zeros((len(y),len(mods)-1),np.int8)
for j,m in enumerate(mods[1:]):
    t=np.zeros(m,np.int8); t[[x*x%m for x in range(1,m)]]=1; qr[:,j]=t[tok[:,j+1]]
idx=np.nonzero(tr)[0]; rng=np.random.default_rng(0); sub=rng.choice(idx,300000,replace=False)
t0=time.time(); g=HistGradientBoostingRegressor(max_iter=300,learning_rate=0.1,max_leaf_nodes=63).fit(qr[sub],y[sub]); report(f"B2 trees on 64 square bits [{time.time()-t0:.0f}s]",g.predict(qr))
ncat=24; t0=time.time(); g=HistGradientBoostingRegressor(max_iter=400,learning_rate=0.1,max_leaf_nodes=63,categorical_features=list(range(ncat))).fit(tok[sub],y[sub]); p3=g.predict(tok); report(f"B3 trees on raw remainders [{time.time()-t0:.0f}s]",p3)
np.save('model/level0_pred.npy',p3.astype(np.float32))
