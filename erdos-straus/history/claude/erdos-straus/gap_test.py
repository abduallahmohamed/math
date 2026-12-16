"""Where does the ~20% gap between the chance model and reality sit?
 1. measured hits vs model-expected hits, split by size of the smaller parameter A and by parity of A*B   (templates with s <= 1000)
 2. are 'square-like' bits of survivors correlated between different primes?  (the chance model assumes they are independent)"""
import numpy as np
from sympy import divisors, primerange
C=np.genfromtxt('dataset/C_final.csv',delimiter=',',names=True,dtype=None,encoding=None); n=C['n'].astype(np.uint64); N=len(n); S=1000
off=np.zeros(S+2,np.int64)
for m in range(1,S+1): off[m+1]=off[m]+(m if m%2 else 0)
H=np.zeros(off[S+1]); 
for m in range(1,S+1,2): H[off[m]:off[m]+m]=np.bincount((n%np.uint64(m)).astype(np.int64),minlength=m)/N
H2=[np.bincount((n%np.uint64(1<<k)).astype(np.int64),minlength=1<<k)/N for k in range(14)]
v2=np.zeros(S+1,np.int64); odd=np.arange(S+1)
for m in range(1,S+1):
    x=m
    while x%2==0: x//=2; v2[m]+=1
    odd[m]=x
exp=np.zeros(10)
for s in range(2,S+1):
    A=np.arange(1,s//2+1); A=A[(np.gcd(A,s)==1)&(2*A<=s)]
    if A.size==0: continue
    B=s-A; oa,ob=odd[A],odd[B]; k=v2[A]+v2[B]+2; cat=np.where(A==1,0,np.where(A==2,1,np.where(A<=10,2,np.where(A<=100,3,4))))*2+((A*B)%2==0)
    for E in divisors(s):
        if E%4!=3: continue
        p=H[off[oa]+((-E)%oa)]*H[off[ob]+((-E)%ob)]*np.array([H2[kk][(-E)%(1<<kk)] for kk in k])
        np.add.at(exp,cat,p)
obs=np.array(open('hitcat_C.txt').read().split(),float)/N
names=["A=1","A=2","A 3-10","A 11-100","A>100"]
print("1. hits per number with s<=1000:   measured   model   measured/model")
for b in range(5):
    for par,pn in ((0,"A*B odd "),(1,"A*B even")):
        i=b*2+par
        if exp[i]>1e-6 or obs[i]>0: print(f"   {names[b]:9} {pn}:   {obs[i]:8.4f}  {exp[i]:8.4f}   {obs[i]/exp[i] if exp[i]>0 else float('nan'):.3f}")
print(f"   TOTAL                 {obs.sum():8.4f}  {exp.sum():8.4f}   {obs.sum()/exp.sum():.3f}")
# 2. correlation between square-like bits at different primes
def bits(pr):
    M=np.zeros((N,len(pr)),np.int8)
    for j,p in enumerate(pr):
        qr=-np.ones(p,np.int8); qr[[x*x%p for x in range(1,p)]]=1; qr[0]=0; M[:,j]=qr[(n%np.uint64(p)).astype(np.int64)]
    return M.astype(np.float32)
def meancorr(Ma,Mb=None):
    a=(Ma-Ma.mean(0))/Ma.std(0); 
    if Mb is None: c=a.T@a/N; return (c.sum()-np.trace(c))/(c.shape[0]*(c.shape[0]-1))
    b=(Mb-Mb.mean(0))/Mb.std(0); return (a.T@b/N).mean()
ranges={"sieve primes 29-179":[p for p in primerange(29,180)],"generic primes 181-1499":list(primerange(181,1500))[:120],"untouched primes 1500-3000":list(primerange(1500,3000))[:120]}
B={k:bits(v) for k,v in ranges.items()}
print("\n2. square-like bit (+1 = n is a square mod p): share of +1, and mean correlation between different primes")
for k,M in B.items(): print(f"   {k:27}: share +1 = {np.mean(M>0):.3f}   mean pairwise correlation inside range = {meancorr(M):+.4f}")
ks=list(B); print(f"   correlation between ranges: sieve~generic {meancorr(B[ks[0]],B[ks[1]]):+.4f}, sieve~untouched {meancorr(B[ks[0]],B[ks[2]]):+.4f}, generic~untouched {meancorr(B[ks[1]],B[ks[2]]):+.4f}")
tot=sum(M.sum(1) for M in B.values()); depth=np.log(C['smin'].astype(float))
print(f"   'squareness score' (sum of all bits) vs log depth: correlation {np.corrcoef(tot,depth)[0,1]:+.3f}   | (noise level for {N} samples ~ {1/np.sqrt(N):.4f})")
