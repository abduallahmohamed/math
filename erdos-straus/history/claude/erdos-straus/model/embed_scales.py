"""Where do numbers of unexplored sizes land in the model's embedding space?
Background: real 19-digit numbers (ordinary / medium / hard) from the training range.
Overlay: freshly built ordinary, medium and hard-type numbers with 30 ... 1000 digits (same definitions, see scale_vs_model.py)."""
import numpy as np, torch, torch.nn as nn, struct, random, json, sys, time
from math import isqrt
sys.path.insert(0,'.'); from depth_big import depth
torch.set_num_threads(1); random.seed(123); rng=np.random.default_rng(123)
G,NR=struct.unpack('<QQ',open('tables/R.bin','rb').read(16)); R=np.fromfile('tables/R.bin',dtype=np.uint64,offset=16).astype(np.int64)
raw=open('tables/masks.bin','rb').read(); P=struct.unpack('<Q',raw[:8])[0]; Q=[int(x) for x in np.frombuffer(raw,dtype=np.uint64,count=P,offset=8)]
NW=[(q+63)//64 for q in Q]; OFF=np.cumsum([0]+NW); MASK=np.frombuffer(raw,dtype=np.uint64,offset=8+8*P).reshape(NR,int(OFF[-1]))
graw=open('tables/generic.bin','rb').read(); ng=struct.unpack('<Q',graw[:8])[0]; GEN=[]; o=8
for _ in range(ng):
    q=struct.unpack('<Q',graw[o:o+8])[0]; GEN.append((int(q),np.frombuffer(graw,dtype=np.uint8,count=q,offset=o+8).astype(bool))); o+=8+q
def solved_vec(ri,i): w=MASK[ri,OFF[i]:OFF[i+1]]; return np.array([(int(w[c//64])>>(c%64))&1 for c in range(Q[i])],bool)
# number of unsolved residues per (class, stage-2 prime): real hard cases of class r occur in proportion to prod_q unsolved_q(r)/q,
# so when residues of the first nfix primes are fixed by CRT the class must be drawn with that weight (not uniformly)
UNS=np.stack([np.array(Q[i])-sum(np.bitwise_count(MASK[:,OFF[i]+w]).astype(np.int64) for w in range(NW[i])) for i in range(P)],1)
def class_weights(nfix):
    w=np.prod(UNS[:,:nfix]/np.array(Q[:nfix],float),axis=1) if nfix else np.ones(NR); w=w*(UNS>0).all(1); return w/w.sum()
def crt(r1,m1,r2,m2): return (r1+m1*((r2-r1)*pow(m1,-1,m2)%m2))%(m1*m2), m1*m2
def hard_numbers(D,want):
    lim=10**(D-11); nfix=0; M=G
    while nfix<P and M*Q[nfix]<lim: M*=Q[nfix]; nfix+=1
    out=[]; CW=class_weights(nfix)
    while len(out)<want:
        ri=int(rng.choice(NR,p=CW)); sv=[solved_vec(ri,i) for i in range(P)]
        r,m=int(R[ri]),G
        for i in range(nfix): r,m=crt(r,m,int(random.choice(np.flatnonzero(~sv[i]))),Q[i])
        klo,khi=10**(D-1)//m+1,10**D//m-1
        for _ in range(40):
            B=2_000_000; K0=random.randrange(klo,max(klo+1,khi-B)); j=np.arange(B,dtype=np.int64); base=r+K0*m
            for i in range(nfix,P):
                q=Q[i]; j=j[~sv[i][(base%q+j*(m%q))%q]]
                if j.size==0: break
            for q,b in GEN:
                if j.size==0: break
                j=j[~b[(base%q+j*(m%q))%q]]
            got=[n for n in (base+int(x)*m for x in j[:1]) if isqrt(n)**2!=n and len(str(n))==D]
            if got: out+=got; break
    return out[:want]
d=np.load('model/data.npz'); mods=d['mods']; off=np.concatenate([[0],np.cumsum(mods)[:-1]]); V=int(mods.sum()); T=len(mods); y=d['y']; sp=d['split']; sl=d['slice']; mu,sd=float(y[sp==0].mean()),float(y[sp==0].std())
class Net(nn.Module):
    def __init__(s,dm=128,layers=4,heads=4):
        super().__init__(); s.emb=nn.Embedding(V,dm); s.pos=nn.Parameter(torch.zeros(T,dm)); s.cls=nn.Parameter(torch.zeros(1,1,dm))
        s.enc=nn.TransformerEncoder(nn.TransformerEncoderLayer(dm,heads,dm*2,dropout=0.1,batch_first=True,norm_first=True),layers,enable_nested_tensor=False)
        s.norm=nn.LayerNorm(dm); s.reg=nn.Linear(dm,1); s.clf=nn.Linear(dm,3)
    def forward(s,t):
        x=s.emb(t)+s.pos; x=torch.cat([s.cls.expand(len(t),-1,-1),x],1); return s.norm(s.enc(x)[:,0])
net=Net(); net.load_state_dict(torch.load('model/level1_best.pt',map_location='cpu')); net.eval()
def embed_tok(tk):
    out=[]
    with torch.no_grad():
        for a in range(0,len(tk),2048): out.append(net(torch.tensor(tk[a:a+2048]+off[None,:])).numpy())
    return np.concatenate(out)
def embed(ns): return embed_tok(np.array([[n%int(m) for m in mods] for n in ns],dtype=np.int64))
t0=time.time(); tok=d['tok'].astype(np.int64); bg={}
for i,k in enumerate(("ordinary","medium","hard")):
    idx=rng.choice(np.nonzero((sl==i)&(sp!=0))[0],4000,replace=False); bg[k]=embed_tok(tok[idx])
SIZES=(30,50,75,100,200,400,700,1000); NS=int(sys.argv[1]) if len(sys.argv)>1 else 150; big={k:[] for k in bg}; dep=[]
for D in SIZES:
    big["ordinary"].append(embed([24*random.randrange(10**(D-1)//24+1,10**D//24)+1 for _ in range(NS)]))
    big["medium"].append(embed([int(R[random.randrange(NR)])+G*random.randrange(10**(D-1)//G+1,10**D//G) for _ in range(NS)]))
    hn=hard_numbers(D,NS); big["hard"].append(embed(hn)); dep.append([depth(n) for n in hn]); print(f"{D} digits built and embedded [{time.time()-t0:.0f}s]",flush=True)
allbg=np.concatenate(list(bg.values())); mean=allbg.mean(0); Vt=np.linalg.svd(allbg-mean,full_matrices=False)[2]; pr=lambda Z:(Z-mean)@Vt[:2].T
mh=bg["hard"].mean(0); Vh=np.linalg.svd(bg["hard"]-mh,full_matrices=False)[2]; ph=lambda Z:(Z-mh)@Vh[:2].T
# how far are the big numbers from the 19-digit cloud of their own kind?  (Mahalanobis distance in the top 10 directions)
print("\nshare of big numbers lying inside the region that holds 99% of 19-digit numbers of the same kind (99% expected if nothing changes)")
stat={}
for k in bg:
    m=bg[k].mean(0); U=np.linalg.svd(bg[k]-m,full_matrices=False)[2][:10]; s=((bg[k]-m)@U.T).std(0); dist=lambda Z:np.sqrt((((Z-m)@U.T/s)**2).sum(1)); thr=np.quantile(dist(bg[k]),0.99)
    stat[k]=[float(np.mean(dist(Z)<=thr)) for Z in big[k]]; print(f"   {k:9}",{D:f"{100*v:.0f}%" for D,v in zip(SIZES,stat[k])})
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt, matplotlib.cm as cm
fig,ax=plt.subplots(1,3,figsize=(19,6)); cmap=cm.viridis; col=lambda i:cmap(i/(len(SIZES)-1))
for k,c in (("ordinary","#c9d6e6"),("medium","#c9e6dc"),("hard","#ecd3c5")): p=pr(bg[k]); ax[0].scatter(p[:,0],p[:,1],s=4,c=c)
for k,mk in (("ordinary","o"),("medium","s"),("hard","^")):
    for i,D in enumerate(SIZES): p=pr(big[k][i]); ax[0].scatter(p[:,0],p[:,1],s=9,marker=mk,color=col(i),alpha=.75,label=f"{D} digits" if k=="ordinary" else None)
ax[0].legend(fontsize=8,title="size of number",markerscale=2); ax[0].set_title("All three kinds. Pale = real 19-digit numbers; coloured = 30 to 1000 digits\n(circle ordinary, square medium, triangle hard-type)")
p=ph(bg["hard"]); ax[1].scatter(p[:,0],p[:,1],s=4,c="#d9d9d9",label="19-digit hard cases")
for i,D in enumerate(SIZES): p=ph(big["hard"][i]); ax[1].scatter(p[:,0],p[:,1],s=10,marker="^",color=col(i),alpha=.8,label=f"{D} digits")
ax[1].legend(fontsize=8,markerscale=2); ax[1].set_title("Hard-type only (own view): coloured by size")
P2=np.concatenate([ph(z) for z in big["hard"]]); dd=np.log10(np.concatenate(dep)); ax[2].scatter(*ph(bg["hard"]).T,s=4,c="#e6e6e6")
sc=ax[2].scatter(P2[:,0],P2[:,1],s=12,c=dd,cmap="plasma",alpha=.9); plt.colorbar(sc,ax=ax[2],label="log10 of exact depth"); ax[2].set_title("Same hard-type points: coloured by exact depth")
for a in ax: a.set_xticks([]); a.set_yticks([])
plt.tight_layout(); plt.savefig('model/embed_scales.png',dpi=105); print("saved model/embed_scales.png")
