"""Erdős–Straus in the 'frequency domain', two meanings.
(1) Additive frequencies: f(n) = number of solutions x<=y<=z of 4/n = 1/x+1/y+1/z, as a signal in n -> FFT.
(2) Multiplicative frequencies (characters): for primes p, how f(p) depends on the quadratic characters of p."""
import numpy as np, json, os, sys
from math import gcd
from fractions import Fraction
from sympy import primerange, legendre_symbol
def f(n):
    c=0
    for x in range(n//4+1,3*n//4+1):
        a,b=4*x-n,n*x; g=gcd(a,b); a//=g; b//=g
        y=np.arange(max(x,b//a+1),2*b//a+1,dtype=np.int64)
        if y.size==0: continue
        d=a*y-b; ok=d>0; y=y[ok]; d=d[ok]; num=b*y
        c+=int(np.count_nonzero((num%d==0)&(num//d>=y)))
    return c
N1,P1=1680,4000
if os.path.exists('f_cache.json'): cache={int(k):v for k,v in json.load(open('f_cache.json')).items()}
else:
    cache={n:f(n) for n in range(2,N1+1)}
    for p in primerange(N1+1,P1+1): cache[p]=f(p)
    json.dump(cache,open('f_cache.json','w'))
fn=np.array([cache[n] for n in range(2,N1+1)],float)
print(f"f(n) for n=2..{N1}: min {int(fn.min())} at n={int(np.argmin(fn))+2}, max {int(fn.max())} at n={int(np.argmax(fn))+2}; every n has a solution: {bool((fn>0).all())}")
# (1) additive spectrum of log f, detrended
n=np.arange(2,N1+1); s=np.log(fn); s=s-np.polyval(np.polyfit(np.log(n),s,1),np.log(n))
S=np.abs(np.fft.rfft(s*np.hanning(len(s)))); fr=np.fft.rfftfreq(len(s))
idx=[i for i in range(2,len(S)-1) if S[i]>S[i-1] and S[i]>S[i+1]]; idx=sorted(idx,key=lambda i:-S[i])[:10]
print("(1) strongest additive frequencies of log f(n)  [frequency ~ fraction => period]:")
for i in idx:
    q=Fraction(fr[i]).limit_denominator(48); print(f"     freq {fr[i]:.4f} ~ {q}  (period {q.denominator})  strength {S[i]/S.max():.2f}")
# (2) characters: primes
pr=[p for p in primerange(11,P1+1)]; fp=np.array([cache[p] for p in pr],float); lf=np.log(fp)
res=lf-np.polyval(np.polyfit(np.log(pr),lf,1),np.log(pr))          # remove growth with p
chars={"(p|3)":[legendre_symbol(p,3) for p in pr],"(p|5)":[legendre_symbol(p,5) for p in pr],"(p|7)":[legendre_symbol(p,7) for p in pr],
       "p=1 mod 4":[1 if p%4==1 else -1 for p in pr],"p=+-1 mod 8":[1 if p%8 in(1,7) else -1 for p in pr],
       "(p|11)":[legendre_symbol(p,11) for p in pr],"(p|13)":[legendre_symbol(p,13) for p in pr]}
print(f"(2) primes 11..{P1}: {len(pr)}.  Correlation of log f(p) (growth removed) with each quadratic character, and mean f ratio (+1 class / -1 class):")
for k,v in chars.items():
    v=np.array(v,dtype=float); print(f"     {k:12}  corr {np.corrcoef(res,v)[0,1]:+.2f}   mean f where +1: {fp[v==1].mean():7.1f}   where -1: {fp[v==-1].mean():7.1f}")
hard=np.array([p%840 in (1,121,169,289,361,529) for p in pr])
print(f"    primes in the six 'square' classes mod 840: {int(hard.sum())}, mean f = {fp[hard].mean():.1f}, min f = {int(fp[hard].min())};  all other primes: mean f = {fp[~hard].mean():.1f}, min f = {int(fp[~hard].min())}")
X=np.column_stack([np.ones(len(pr))]+[np.array(chars[k],dtype=float) for k in ("(p|3)","(p|5)","(p|7)","p=1 mod 4","p=+-1 mod 8")]); coef,*_=np.linalg.lstsq(X,res,rcond=None)
print("    share of variance of log f(p) explained by 5 quadratic characters: %.0f%%"%(100*(1-((res-X@coef)**2).sum()/((res-res.mean())**2).sum())))
if len(sys.argv)>1:
    import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
    fig,ax=plt.subplots(1,3,figsize=(17,5))
    ax[0].semilogy(n,fn,lw=.6,c="#257de0"); ax[0].set_title("Signal: number of solutions f(n)"); ax[0].set_xlabel("n")
    ax[1].plot(fr,S/S.max(),lw=.8,c="#257de0"); ax[1].set_title("Additive spectrum of log f(n)\npeaks at simple fractions = periodic structure in n"); ax[1].set_xlabel("frequency (cycles per step of n)")
    for i in idx[:6]:
        q=Fraction(fr[i]).limit_denominator(48); ax[1].annotate(str(q),(fr[i],S[i]/S.max()),fontsize=9,ha="center",va="bottom")
    ks=list(chars); cs=[np.corrcoef(res,np.array(chars[k],dtype=float))[0,1] for k in ks]
    ax[2].barh(ks[::-1],cs[::-1],color="#f47230",height=.5); ax[2].axvline(0,c="#888",lw=.8); ax[2].set_title("Multiplicative 'frequencies' (primes only)\ncorrelation of log f(p) with quadratic characters"); ax[2].set_xlabel("correlation")
    plt.tight_layout(); plt.savefig(sys.argv[1],dpi=110); print("saved",sys.argv[1])
