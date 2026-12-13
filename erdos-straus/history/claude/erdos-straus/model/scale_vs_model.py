"""Model as a yardstick across scales it never saw.
At each size (30 ... 1000 digits) build three kinds of number with the SAME definitions as the training data:
   ordinary   : random n = 1 (mod 24)
   medium     : stage-1 survivor  (n mod G in R)
   hard-type  : survives stage 1, all 32 stage-2 prime masks and all 198 generic primes, and is not a square
then compare the model's predicted depth (it only sees 65 remainders, so size is invisible to it) with the exact depth (depth_big).
Hard-type numbers are built by the Chinese remainder theorem on as many sieve primes as fit, plus rejection sampling for the rest."""
import numpy as np, torch, torch.nn as nn, struct, random, time, json, sys
from math import isqrt
sys.path.insert(0,'.'); from depth_big import depth
torch.set_num_threads(2); random.seed(77); rng=np.random.default_rng(77)
G,NR=struct.unpack('<QQ',open('tables/R.bin','rb').read(16)); R=np.fromfile('tables/R.bin',dtype=np.uint64,offset=16).astype(np.int64)
raw=open('tables/masks.bin','rb').read(); P=struct.unpack('<Q',raw[:8])[0]; Q=[int(x) for x in np.frombuffer(raw,dtype=np.uint64,count=P,offset=8)]
NW=[(q+63)//64 for q in Q]; OFF=np.cumsum([0]+NW); MASK=np.frombuffer(raw,dtype=np.uint64,offset=8+8*P).reshape(NR,int(OFF[-1]))
graw=open('tables/generic.bin','rb').read(); ng=struct.unpack('<Q',graw[:8])[0]; GEN=[]; o=8
for _ in range(ng):
    q=struct.unpack('<Q',graw[o:o+8])[0]; GEN.append((int(q),np.frombuffer(graw,dtype=np.uint8,count=q,offset=o+8).astype(bool))); o+=8+q
def solved_vec(ri,i):                       # boolean vector over residues mod Q[i] for class index ri
    w=MASK[ri,OFF[i]:OFF[i+1]]; return np.array([(int(w[c//64])>>(c%64))&1 for c in range(Q[i])],bool)
# number of unsolved residues per (class, stage-2 prime): real hard cases of class r occur in proportion to prod_q unsolved_q(r)/q,
# so when residues of the first nfix primes are fixed by CRT the class must be drawn with that weight (not uniformly)
UNS=np.stack([np.array(Q[i])-sum(np.bitwise_count(MASK[:,OFF[i]+w]).astype(np.int64) for w in range(NW[i])) for i in range(P)],1)
def class_weights(nfix):
    w=np.prod(UNS[:,:nfix]/np.array(Q[:nfix],float),axis=1) if nfix else np.ones(NR); w=w*(UNS>0).all(1); return w/w.sum()
def crt(r1,m1,r2,m2): return (r1+m1*((r2-r1)*pow(m1,-1,m2)%m2))%(m1*m2), m1*m2
def hard_numbers(D,want):
    lim=10**(D-11); nfix=0; M=G          # leave at least 1e10 free multiples so trial windows stay inside the D-digit range
    while nfix<P and M*Q[nfix]<lim: M*=Q[nfix]; nfix+=1
    out=[]; tries=0; CW=class_weights(nfix)
    while len(out)<want:
        ri=int(rng.choice(NR,p=CW)); sv=[solved_vec(ri,i) for i in range(P)]
        r,m=int(R[ri]),G
        for i in range(nfix): r,m=crt(r,m,int(random.choice(np.flatnonzero(~sv[i]))),Q[i])
        klo,khi=10**(D-1)//m+1,10**D//m-1
        for _ in range(40):
            B=2_000_000; K0=random.randrange(klo,max(klo+1,khi-B)); j=np.arange(B,dtype=np.int64); base=r+K0*m; tries+=B
            for i in range(nfix,P):
                q=Q[i]; res=(base%q+j*(m%q))%q; j=j[~sv[i][res]]
                if j.size==0: break
            for q,b in GEN:
                if j.size==0: break
                res=(base%q+j*(m%q))%q; j=j[~b[res]]
            got=[base+int(x)*m for x in j[:2]]; got=[n for n in got if isqrt(n)**2!=n and len(str(n))==D]
            if got: out+=got; break
    return out[:want],nfix,tries
d=np.load('model/data.npz'); mods=d['mods']; off=np.concatenate([[0],np.cumsum(mods)[:-1]]); V=int(mods.sum()); T=len(mods); y=d['y']; sp=d['split']; mu,sd=float(y[sp==0].mean()),float(y[sp==0].std())
class Net(nn.Module):
    def __init__(s,dm=128,layers=4,heads=4):
        super().__init__(); s.emb=nn.Embedding(V,dm); s.pos=nn.Parameter(torch.zeros(T,dm)); s.cls=nn.Parameter(torch.zeros(1,1,dm))
        s.enc=nn.TransformerEncoder(nn.TransformerEncoderLayer(dm,heads,dm*2,dropout=0.1,batch_first=True,norm_first=True),layers,enable_nested_tensor=False)
        s.norm=nn.LayerNorm(dm); s.reg=nn.Linear(dm,1); s.clf=nn.Linear(dm,3)
    def forward(s,t):
        x=s.emb(t)+s.pos; x=torch.cat([s.cls.expand(len(t),-1,-1),x],1); z=s.norm(s.enc(x)[:,0]); return s.reg(z).squeeze(-1),s.clf(z)
net=Net(); net.load_state_dict(torch.load('model/level1_best.pt',map_location='cpu')); net.eval()
def predict(ns):
    tk=np.array([[n%int(m) for m in mods] for n in ns],dtype=np.int64)+off[None,:]
    with torch.no_grad(): p,c=net(torch.tensor(tk))
    return np.exp(p.numpy()*sd+mu),c.argmax(1).numpy()
base=d['depth'][(d['slice']==2)]; res=[]; t0=time.time(); NH=int(sys.argv[1]) if len(sys.argv)>1 else 300; NE=300
def ks(a,b):
    xs=np.unique(np.concatenate([a,b])); F=lambda v:np.searchsorted(np.sort(v),xs,side='right')/len(v); return float(np.max(np.abs(F(a)-F(b)))),1.36*np.sqrt((len(a)+len(b))/(len(a)*len(b)))
print(f"baseline (19 digits, training range): hard cases median depth {int(np.median(base))}, 90% {int(np.percentile(base,90))}\n")
for D in (30,50,75,100,200,400,700,1000):
    row={"digits":D}
    for kind in ("ordinary","medium","hard"):
        if kind=="ordinary": ns=[24*random.randrange(10**(D-1)//24+1,10**D//24)+1 for _ in range(NE)]
        elif kind=="medium": ns=[int(R[random.randrange(NR)])+G*random.randrange(10**(D-1)//G+1,10**D//G) for _ in range(NE)]
        else: ns,nfix,tries=hard_numbers(D,NH); row["crt_primes"]=nfix; row["tries"]=tries
        tr=np.array([depth(n) for n in ns]); pr,cl=predict(ns); assert (tr>0).all()
        row[kind]={"n":len(ns),"true_median":float(np.median(tr)),"true_p90":float(np.percentile(tr,90)),"true_max":int(tr.max()),"pred_median":float(np.median(pr)),
                   "class_ok":float(np.mean(cl==("ordinary","medium","hard").index(kind))),"corr":float(np.corrcoef(np.log(tr),np.log(pr))[0,1]),"true":tr.tolist(),"pred":pr.tolist()}
    k,crit=ks(np.array(row["hard"]["true"]),base); row["ks"]=k; row["ks_noise"]=crit; res.append(row); json.dump(res,open('model/scale_vs_model.json','w'))
    h=row["hard"]; print(f"{D:5} digits | hard-type: true median {h['true_median']:6.0f} (90% {h['true_p90']:6.0f}, max {h['true_max']:6}) model {h['pred_median']:6.0f} class right {100*h['class_ok']:3.0f}% | gap to 19-digit curve {k:.3f} (noise {crit:.3f}) | medium: true {row['medium']['true_median']:4.0f} model {row['medium']['pred_median']:4.0f} | ordinary: true {row['ordinary']['true_median']:3.0f} model {row['ordinary']['pred_median']:3.0f} | [{time.time()-t0:.0f}s]",flush=True)
print("DONE")
