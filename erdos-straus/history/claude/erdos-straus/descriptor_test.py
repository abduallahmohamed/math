"""Quick test of descriptor ideas on the 107,174 hardest numbers (slice C), target = log(depth).
 D1  binary 'square-like' descriptor : bit i = [n is a quadratic residue mod p_i], 128 primes  -> Hamming distance
 D2  integer 'neighbour' descriptor  : for shifts E = 3,7,...,255: number of distinct primes <= 97 dividing (n+E)/4   (SIFT-like histogram)
 D3  binary 'divisibility image'     : rows = shifts E (64), columns = primes p <= 97 (24): bit = [p divides (n+E)/4]
Evaluation without training: k-nearest-neighbour regression on held-out numbers, and simple correlations."""
import numpy as np, time
from sympy import primerange
rng=np.random.default_rng(0)
C=np.genfromtxt('dataset/C_final.csv',delimiter=',',names=True,dtype=None,encoding=None)
n=np.array([int(x) for x in C['n']],dtype=object); y=np.log(C['smin'].astype(float)); N=len(n)
P1=list(primerange(5,1000))[:128]; t=time.time()
n64=C['n'].astype(np.uint64)
D1=np.zeros((N,len(P1)),np.uint8)
for j,p in enumerate(P1):
    r=(n64%np.uint64(p)).astype(np.int64); qr=np.zeros(p,np.uint8); qr[[x*x%p for x in range(1,p)]]=1; D1[:,j]=qr[r]
P2=list(primerange(3,98)); E=np.arange(3,256,4,dtype=np.int64)
D3=np.zeros((N,len(E),len(P2)),np.uint8)
for j,p in enumerate(P2):
    r=(n64%np.uint64(4*p)).astype(np.int64)
    for i,e in enumerate(E): D3[:,i,j]=((r+e)%(4*p)==0)
D2=D3.sum(2).astype(np.float32)
print(f"built descriptors in {time.time()-t:.0f}s: D1 {D1.shape[1]} bits, D2 {D2.shape[1]} ints, D3 {D3.shape[1]}x{D3.shape[2]} bits")
print("D1: share of ones per number: mean %.3f (random number would be ~0.5)"%D1.mean())
c=[np.corrcoef(D1[:,j],y)[0,1] if D1[:,j].std()>0 else 0 for j in range(D1.shape[1])]
print("D1: correlation of single bits with log depth: max |r| = %.3f, bits with |r|>0.02: %d of %d; popcount vs log depth r = %.3f"%(np.max(np.abs(c)),int((np.abs(c)>0.02).sum()),len(c),np.corrcoef(D1.sum(1),y)[0,1]))
print("D2: correlation of total small-prime hits over all shifts with log depth: r = %.3f ; of hits at the first 8 shifts: r = %.3f"%(np.corrcoef(D2.sum(1),y)[0,1],np.corrcoef(D2[:,:8].sum(1),y)[0,1]))
idx=rng.permutation(N); te=idx[:3000]; tr=idx[3000:]
def knn(Xtr,Xte,k=25,metric='ham'):
    pred=np.zeros(len(Xte),np.float32)
    for a in range(0,len(Xte),200):
        q=Xte[a:a+200].astype(np.float32); B=Xtr.astype(np.float32)
        d=(q*q).sum(1)[:,None]+(B*B).sum(1)[None,:]-2*q@B.T
        nn=np.argpartition(d,k,axis=1)[:,:k]; pred[a:a+200]=y[tr][nn].mean(1)
    return pred
def r2(p): return 1-((y[te]-p)**2).sum()/((y[te]-y[tr].mean())**2).sum()
for name,X in (("D1 square bits (Hamming)",D1),("D2 neighbour counts (L2)",D2),("D3 divisibility image (Hamming)",D3.reshape(N,-1))):
    t=time.time(); p=knn(X[tr],X[te]); print(f"kNN on {name:34}: R^2 on held-out = {r2(p):+.3f}   [{time.time()-t:.0f}s]")
# linear probe on D3 (ridge)
X=D3.reshape(N,-1).astype(np.float32); Xm=X[tr].mean(0); A=X[tr]-Xm; w=np.linalg.solve(A.T@A+50*np.eye(A.shape[1],dtype=np.float32),A.T@(y[tr]-y[tr].mean()))
p=(X[te]-Xm)@w+y[tr].mean(); print(f"ridge on D3 divisibility image: R^2 on held-out = {r2(p):+.3f}")
W=w.reshape(len(E),len(P2)); top=np.argsort(w)[:8]
print("most depth-reducing cells (shift E, prime p):",[(int(E[i//len(P2)]),int(P2[i%len(P2)])) for i in top])
