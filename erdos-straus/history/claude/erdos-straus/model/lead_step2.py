"""Step 2: is the 'remainder 1' lead real?  Dose-response on all hard cases we already solved (no model involved).
 score(n) = number of small moduli m (16, 5, 7, 11, ..., 47) for which n = 1 (mod m).
 If remainder 1 makes numbers deeper, depth must rise steadily with the score.
 Control: the same score built from another fixed square remainder (4) instead of 1."""
import numpy as np
from scipy.stats import spearmanr
d=np.load('model/data.npz'); mods=list(d['mods']); sl=d['slice']; tok=d['tok']; y=d['y']; depth=d['depth']
H=np.nonzero(sl>=2)[0]; S=[16,5,7,11,13,17,19,23,29,31,37,41,43,47]; cols=[mods.index(m) for m in S]
T=tok[H][:,cols].astype(np.int64); dep=depth[H]; ly=y[H]; N=len(H)
print(f"hard cases: {N}   overall median depth {int(np.median(dep))}, share deeper than 3000: {100*np.mean(dep>3000):.3f}%\n")
def table(score,name):
    print(f"{name}\n score   numbers   median depth   99% depth   share > 3000   share > 5000")
    for s in range(0,int(score.max())+1):
        m=score==s
        if m.sum()<300: 
            if m.sum()>0: print(f"  {s:2}     {int(m.sum()):7}   (too few)")
            continue
        print(f"  {s:2}     {int(m.sum()):7}      {int(np.median(dep[m])):5}        {int(np.percentile(dep[m],99)):5}       {100*np.mean(dep[m]>3000):6.3f}%      {100*np.mean(dep[m]>5000):6.4f}%")
    r,p=spearmanr(score,ly); print(f" rank correlation of score with depth: {r:+.4f}  (p = {p:.1e})\n")
one=(T==1).sum(1); table(one,"A. score = how many of the 14 moduli give remainder 1")
four=(T[:,1:]==4).sum(1); table(four,"B. control: how many of the 13 odd moduli give remainder 4 (also a square, but not 1)")
print("C. each modulus alone: deep share (>3000) when remainder is 1 versus any other remainder")
for j,m in enumerate(S):
    a=T[:,j]==1; ra,rb=np.mean(dep[a]>3000),np.mean(dep[~a]>3000); se=np.sqrt(ra*(1-ra)/a.sum()+rb*(1-rb)/(~a).sum())
    print(f"   mod {m:2}: remainder 1 -> {100*ra:.3f}%   other -> {100*rb:.3f}%   ratio {ra/rb:.2f}   ({(ra-rb)/se:+.1f} sigma)   median depth {int(np.median(dep[a]))} vs {int(np.median(dep[~a]))}")
top=np.argsort(-one)[:5]
print("\nhard cases with the highest score:"); 
for i in top: print(f"   n = {int(d['n'][H[i]]):,}  score {int(one[i])}  depth {int(dep[i])}")
