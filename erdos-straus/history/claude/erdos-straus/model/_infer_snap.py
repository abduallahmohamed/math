"""Number in -> model prediction out, with every step shown and checked against the exact solver.
usage: python3 model/infer.py [n ...]      (no arguments: a fixed set of examples from the unseen test splits)"""
import numpy as np, torch, torch.nn as nn, sys, subprocess, os, glob
from fractions import Fraction
sys.path.insert(0,'.'); import families
torch.set_num_threads(1)
d=np.load('model/data.npz'); mods=d['mods']; off=np.concatenate([[0],np.cumsum(mods)[:-1]]); V=int(mods.sum()); T=len(mods)
y=d['y']; sp=d['split']; mu,sd=float(y[sp==0].mean()),float(y[sp==0].std())
class Net(nn.Module):
    def __init__(s,dm=128,layers=4,heads=4):
        super().__init__(); s.emb=nn.Embedding(V,dm); s.pos=nn.Parameter(torch.zeros(T,dm)); s.cls=nn.Parameter(torch.zeros(1,1,dm))
        s.enc=nn.TransformerEncoder(nn.TransformerEncoderLayer(dm,heads,dm*2,dropout=0.1,batch_first=True,norm_first=True),layers)
        s.norm=nn.LayerNorm(dm); s.reg=nn.Linear(dm,1); s.clf=nn.Linear(dm,3)
    def embed(s,t):
        x=s.emb(t)+s.pos; x=torch.cat([s.cls.expand(len(t),-1,-1),x],1); return s.norm(s.enc(x)[:,0])
    def forward(s,t): z=s.embed(t); return s.reg(z).squeeze(-1),s.clf(z),z
net=Net(); net.load_state_dict(torch.load('model/level1_snapshot.pt',map_location='cpu')); net.eval()
def tokens(n): return [int(n%int(m)) for m in mods]
def run(ns):
    tk=np.array([tokens(n) for n in ns],dtype=np.int64); 
    with torch.no_grad(): p,c,z=net(torch.tensor(tk+off[None,:]))
    return tk,np.exp(p.numpy()*sd+mu),torch.softmax(c,1).numpy(),z.numpy()
def exact(ns):
    open('model/_q.txt','w').write('\n'.join(map(str,ns))+'\n'); subprocess.run(['./labeler','model/_q.txt','model/_q.csv','1','60000','1000'],check=True)
    return np.genfromtxt('model/_q.csv',delimiter=',',names=True,dtype=None,encoding=None)
def cert(n,s):
    from math import gcd
    for A in range(1,s//2+1):
        B=s-A
        if gcd(A,B)!=1: continue
        m=4*A*B; E=m-n%m
        if E<=s and s%E==0: return A,B,E
if len(sys.argv)>1: ns=[int(x) for x in sys.argv[1:]]; tags=["given"]*len(ns)
else:
    rng=np.random.default_rng(5); ns=[];tags=[]
    for split,sl,nm,k in ((1,0,"random number (unseen)",2),(1,1,"stage-1 survivor (unseen)",2),(1,2,"final survivor (unseen)",3),(3,3,"final survivor, next decade",3)):
        idx=np.nonzero((sp==split)&(d['slice']==sl))[0]
        for i in rng.choice(idx,k,replace=False): ns.append(int(d['n'][i])); tags.append(nm)
    ns+= [827741292794445481,317377586237342401,2438260132628360041]; tags+=["record-type hard case"]*3
tk,pred,prob,z=run(ns); ex=exact(ns)
ex=np.atleast_1d(ex)
for i,n in enumerate(ns):
    s=int(ex['smin'][i]); A,B,E=cert(n,s); x,yy,zz=families.triple(n,1,(A,B,E))
    assert Fraction(1,x)+Fraction(1,yy)+Fraction(1,zz)==Fraction(4,n)
    print(f"\n[{tags[i]}]  n = {n:,}")
    print(f"  INPUT  tokens (n mod 16, 3, 5, 7, 11, 13, 17, 19, 23, 29, ...): {tk[i][:12].tolist()} ... {len(mods)} tokens")
    print(f"  MODEL  predicted depth {pred[i]:8.1f}   | class guess: random {prob[i][0]:.2f}  stage-1 survivor {prob[i][1]:.2f}  final survivor {prob[i][2]:.2f}")
    print(f"  EXACT  true depth      {s:8d}   | hard class: {bool(ex['in_R'][i])}  solved by sieve prime index: {int(ex['kill2'][i])}  shallow solutions: {int(ex['count'][i])}")
    print(f"         certificate (A,B,E) = ({A},{B},{E})  ->  4/n = 1/{x} + 1/{yy} + 1/{zz}   [checked with exact fractions]")
tr=np.log(np.array([int(v) for v in ex['smin']],float)); pr=np.log(pred)
print(f"\nsummary over {len(ns)} examples: correlation(log predicted, log true) = {np.corrcoef(pr,tr)[0,1]:.3f}; median ratio predicted/true = {np.median(pred/np.exp(tr)):.2f}")
