"""Path B: is the depth of the hardest numbers explained by pure chance?
Depth(n) = smallest s = A+B (gcd(A,B)=1) such that some E | s has n = -E (mod 4AB)   [family-1 certificate].
Chance model: every template (A,B,E) is an independent trial that succeeds with probability
      P(n = -E mod 2-part) * P(n = -E mod odd part of A) * P(n = -E mod odd part of B),
where each factor is the measured frequency of that residue among the 107,174 survivors (so everything the sieve
already knows is built in), and the three factors and all templates are treated as independent.
Prediction: P(depth > s) = exp(-L(s)),  L(s) = sum of template probabilities up to s.  Compared with the measured depths."""
import numpy as np, sys, time, json
from sympy import divisors
C=np.genfromtxt('dataset/C_final.csv',delimiter=',',names=True,dtype=None,encoding=None)
n=C['n'].astype(np.uint64); depth=C['smin'].astype(np.int64); cnt=C['count'].astype(np.int64); N=len(n); S=6000; t0=time.time()
# measured residue frequencies of survivors: odd moduli m <= S, and powers of two
off=np.zeros(S+2,np.int64); 
for m in range(1,S+1): off[m+1]=off[m]+(m if m%2 else 0)
H=np.zeros(off[S+1],np.float32)
for m in range(1,S+1,2): H[off[m]:off[m]+m]=np.bincount((n%np.uint64(m)).astype(np.int64),minlength=m)/N
K2=16; H2=[np.bincount((n%np.uint64(1<<k)).astype(np.int64),minlength=1<<k)/N for k in range(K2+1)]
v2=np.zeros(S+1,np.int64); odd=np.arange(S+1)
for m in range(1,S+1):
    x=m
    while x%2==0: x//=2; v2[m]+=1
    odd[m]=x
print(f"residue tables built [{time.time()-t0:.0f}s]")
haz=np.zeros(S+1); haz_naive=np.zeros(S+1); ntempl=0
for s in range(2,S+1):
    A=np.arange(1,(s-1)//2+1); A=A[np.gcd(A,s)==1]
    if A.size==0: continue
    B=s-A; oa,ob=odd[A],odd[B]; k=v2[A]+v2[B]+2
    for E in divisors(s):
        if E%4!=3: continue
        ntempl+=A.size
        p=H[off[oa]+((-E)%oa)]*H[off[ob]+((-E)%ob)]
        p2=np.array([H2[kk][(-E)%(1<<kk)] for kk in k]) if (k>2).any() else np.full(A.size,H2[2][(-E)%4])
        haz[s]+=float((p*p2).sum()); haz_naive[s]+=float((4.0/(4.0*A*B)).sum())      # naive: uniform n = 1 mod 4, hit chance 1/(AB)
L=np.cumsum(haz); Ln=np.cumsum(haz_naive); print(f"templates with s <= {S}: {ntempl}  [{time.time()-t0:.0f}s]")
emp=np.array([(depth>s).mean() for s in range(S+1)])
print("\n   s    measured P(depth>s)   chance model   naive model (no sieve knowledge)")
for s in (50,100,200,300,475,700,1000,1500,2000,3000,4000,5000,6000): print(f"{s:5}   {emp[s]:.5f}             {np.exp(-L[s]):.5f}         {np.exp(-Ln[s]):.2e}")
def quant(Lc,q): return int(np.searchsorted(-Lc,np.log(q)*-1)) if False else int(np.argmax(np.exp(-Lc)<=q))
print("\nquantile      measured   chance model")
for name,q in (("median",0.5),("90%",0.1),("99%",0.01),("99.9%",0.001)):
    print(f"{name:8}      {int(np.percentile(depth,100*(1-q))):6}     {quant(L,q):6}")
print(f"count of solutions with s<=1000:  measured mean {cnt.mean():.3f}, model mean L(1000) = {L[1000]:.3f} | measured share with none {np.mean(cnt==0):.4f}, model exp(-L) = {np.exp(-L[1000]):.4f} | measured variance {cnt.var():.3f} (Poisson would equal the mean)")
# growth of L and extrapolation of record depth
ss=np.arange(200,S+1); a,b=np.polyfit(np.log(ss),L[ss],1); a2=np.polyfit(np.log(ss),np.log(L[ss]),1)
print(f"\nshape of L(s): fit L = {a:.3f}*ln(s) + {b:.3f} (rms err {np.sqrt(np.mean((a*np.log(ss)+b-L[ss])**2)):.3f});  power-of-log fit L ~ (ln s)^{a2[0]*np.log(ss).mean()/1:.2f}?  L(1000)={L[1000]:.2f} L(3000)={L[3000]:.2f} L(6000)={L[6000]:.2f}")
print(f"record among {N} survivors: measured {depth.max()}, model predicts the depth where exp(-L) = 1/N, i.e. L = {np.log(N):.2f}; L(6000) = {L[6000]:.2f} -> extrapolated s = {np.exp((np.log(N)-b)/a):.0f}")
json.dump({"s":list(range(S+1)),"emp":emp.tolist(),"model":np.exp(-L).tolist(),"naive":np.exp(-Ln).tolist(),"L":L.tolist(),"fit":[float(a),float(b)],"N":N,"max":int(depth.max())},open('random_model.json','w'))
if len(sys.argv)>1:
    import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
    fig,ax=plt.subplots(1,2,figsize=(14,5)); s=np.arange(S+1)
    ax[0].semilogy(s[30:],emp[30:],c="#257de0",lw=2,label="measured (107,174 hardest numbers)"); ax[0].semilogy(s[30:],np.exp(-L[30:]),c="#f47230",lw=1.5,ls="--",label="chance model")
    ax[0].set_ylim(5e-6,1.2); ax[0].set_xlabel("depth s"); ax[0].set_ylabel("share of numbers with depth > s"); ax[0].set_title("Depth of hardest numbers vs pure-chance prediction"); ax[0].legend(); ax[0].grid(alpha=.3,which="both")
    ax[1].plot(np.log(s[50:]),L[50:],c="#f47230",lw=1.5,ls="--",label="model: expected number of working templates up to s"); ax[1].plot(np.log(s[50:]),-np.log(np.maximum(emp[50:],1e-9)),c="#257de0",lw=2,label="measured: -ln(share with depth > s)")
    ax[1].set_xlabel("ln(s)"); ax[1].set_ylabel("L(s)"); ax[1].set_title("Growth of solving chances with depth"); ax[1].legend(); ax[1].grid(alpha=.3)
    plt.tight_layout(); plt.savefig(sys.argv[1],dpi=110); print("saved",sys.argv[1])
