"""Chance model with the sieve's own templates marked as spent.
A family-1 template (A,B,E) is the residue class n = -E (mod 4AB).  It is spent (probability 0 for every survivor) when its
modulus m = 4AB is one the sieve tables contain for this family:
   stage 1 : m divides G
   stage 2 : m = q*d, q prime in 29..179 dividing m exactly once, d | G, m <= 300000
   generic : m = q*d, q prime in 181..1499, d | 24
All other templates keep the independent-coin probability from measured residue frequencies."""
import numpy as np, json
from sympy import divisors, factorint
C=np.genfromtxt('dataset/C_final.csv',delimiter=',',names=True,dtype=None,encoding=None); n=C['n'].astype(np.uint64); N=len(n); depth=C['smin'].astype(np.int64)
G=892371480; S=6000
off=np.zeros(S+2,np.int64)
for m in range(1,S+1): off[m+1]=off[m]+(m if m%2 else 0)
H=np.zeros(off[S+1],np.float32)
for m in range(1,S+1,2): H[off[m]:off[m]+m]=np.bincount((n%np.uint64(m)).astype(np.int64),minlength=m)/N
H2=[np.bincount((n%np.uint64(1<<k)).astype(np.int64),minlength=1<<k)/N for k in range(17)]
v2=np.zeros(S+1,np.int64); odd=np.arange(S+1); LP=np.ones(S+1,np.int64); SM=np.ones(S+1,np.int64)   # SM[m]: m divides G-part? handled below
for m in range(1,S+1):
    x=m
    while x%2==0: x//=2; v2[m]+=1
    odd[m]=x
isP=np.zeros(S+1,bool)
for p in range(2,S+1):
    if all(p%d for d in range(2,int(p**.5)+1)): LP[p::p]=p; isP[p]=True
# per integer x <= S: does x divide G ; is x = q * (divisor of G) with q a single prime in 29..179 ; etc.  Work on m = 4AB directly (vectorised with gcd).
def spent(A,B):
    m=4*A*B; g=np.gcd(m,G); st1=(g==m)
    rest=m//g                                   # part of m not absorbed by G
    mp=np.maximum(LP[A],LP[B])
    # stage 2: rest must be exactly one prime q in 29..179  (then m = q * g with g | G)
    st2=(rest>=29)&(rest<=179)&isP[np.minimum(rest,S)]&(m<=300000)&(rest<=S)
    # generic: m = q*d with d | 24  -> A*B in {q, 2q, 3q, 6q}, q prime 181..1499
    ab=A*B; q=mp; d=ab//q; gen=(q>=181)&(q<=1499)&(ab%q==0)&np.isin(d,[1,2,3,6])
    return st1|st2|gen
haz=np.zeros(S+1); haz0=np.zeros(S+1); nsp=0; ntem=0; cat_exp=np.zeros(6)
for s in range(2,S+1):
    A=np.arange(1,s//2+1); A=A[(np.gcd(A,s)==1)&(2*A<=s)]
    if A.size==0: continue
    B=s-A; oa,ob=odd[A],odd[B]; k=v2[A]+v2[B]+2; sp=spent(A,B); mp=np.maximum(LP[A],LP[B]); m=4*A*B
    cat=np.where(A==1,0,np.where(mp<=23,1,np.where(mp<=179,np.where(m<=300000,2,3),np.where(mp<=1499,4,5))))
    for E in divisors(s):
        if E%4!=3: continue
        p=H[off[oa]+((-E)%oa)]*H[off[ob]+((-E)%ob)]*np.array([H2[kk][(-E)%(1<<kk)] for kk in k])
        haz0[s]+=float(p.sum()); p=np.where(sp&(A>1),0.0,p); haz[s]+=float(p.sum()); nsp+=int((sp&(A>1)).sum()); ntem+=A.size
        if s<=1000: np.add.at(cat_exp,cat,p)
L=np.cumsum(haz); L0=np.cumsum(haz0); emp=np.array([(depth>s).mean() for s in range(S+1)])
print(f"templates up to {S}: {ntem}, marked spent: {nsp} ({100*nsp/ntem:.2f}%)")
obs=np.array(open('hitcat2_C.txt').read().split(),float)[:6]/N
names=["A = 1","all primes <= 23","largest prime 29-179, modulus <= 300000","largest prime 29-179, modulus > 300000","largest prime 181-1499","largest prime > 1499"]
print("\nhits per number (s <= 1000):                    measured   exact model   ratio")
for i in range(5): print(f"  {names[i]:42} {obs[i]:8.4f}   {cat_exp[i]:8.4f}     {obs[i]/cat_exp[i] if cat_exp[i]>0 else float('nan'):.3f}")
print(f"  {'TOTAL':42} {obs.sum():8.4f}   {cat_exp.sum():8.4f}     {obs.sum()/cat_exp.sum():.3f}   (before fix: {obs.sum()/L0[1000]:.3f})")
print("\n   s     measured P(depth>s)   exact model   old model")
for s in (100,200,475,1000,2000,3000,4000,6000): print(f"{s:6}   {emp[s]:.5f}             {np.exp(-L[s]):.5f}       {np.exp(-L0[s]):.5f}")
q=lambda Lc,x:int(np.argmax(np.exp(-Lc)<=x))
print("\nquantile   measured   exact model   old model")
for nm,x in (("median",.5),("90%",.1),("99%",.01),("99.9%",.001)): print(f"{nm:8}   {int(np.percentile(depth,100*(1-x))):6}     {q(L,x):6}       {q(L0,x):6}")
print(f"\nshallow-solution count: measured mean {C['count'].mean():.3f}, exact model {L[1000]:.3f}; share with none: measured {np.mean(C['count']==0):.4f}, model {np.exp(-L[1000]):.4f}")
json.dump({"emp":emp.tolist(),"model":np.exp(-L).tolist(),"old":np.exp(-L0).tolist()},open('random_model_exact.json','w'))
