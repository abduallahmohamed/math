"""Level 1: token model.  Each number is 65 tokens (modulus, remainder); a small transformer reads them and predicts log(depth),
with an auxiliary head for the slice (random / stage-1 survivor / final survivor).  The pooled vector is the number's embedding."""
import numpy as np, torch, torch.nn as nn, time, json, sys
torch.set_num_threads(2); torch.manual_seed(0); np.random.seed(0)
dev='mps' if torch.backends.mps.is_available() else 'cpu'
d=np.load('model/data.npz'); mods=d['mods']; off=np.concatenate([[0],np.cumsum(mods)[:-1]]); V=int(mods.sum()); T=len(mods)
tok=torch.tensor((d['tok'].astype(np.int64)+off[None,:])); y=torch.tensor(d['y']); sl=torch.tensor(np.minimum(d['slice'],2).astype(np.int64)); sp=d['split']; slice_np=d['slice']
mu,sd=float(y[sp==0].mean()),float(y[sp==0].std())
class Net(nn.Module):
    def __init__(s,dm=128,layers=4,heads=4):
        super().__init__(); s.emb=nn.Embedding(V,dm); s.pos=nn.Parameter(torch.zeros(T,dm)); s.cls=nn.Parameter(torch.zeros(1,1,dm))
        s.enc=nn.TransformerEncoder(nn.TransformerEncoderLayer(dm,heads,dm*2,dropout=0.1,batch_first=True,norm_first=True),layers)
        s.norm=nn.LayerNorm(dm); s.reg=nn.Linear(dm,1); s.clf=nn.Linear(dm,3)
    def embed(s,t):
        x=s.emb(t)+s.pos; x=torch.cat([s.cls.expand(len(t),-1,-1),x],1); return s.norm(s.enc(x)[:,0])
    def forward(s,t): z=s.embed(t); return s.reg(z).squeeze(-1),s.clf(z)
net=Net().to(dev); EP=int(sys.argv[1]) if len(sys.argv)>1 else 12; BS=2048
tr=np.nonzero(sp==0)[0]; steps=EP*(len(tr)//BS); opt=torch.optim.AdamW(net.parameters(),lr=2e-3,weight_decay=0.01); sched=torch.optim.lr_scheduler.OneCycleLR(opt,2e-3,total_steps=steps,pct_start=0.1)
def predict(idx):
    net.eval(); out=[]
    with torch.no_grad():
        for a in range(0,len(idx),8192): out.append(net(tok[idx[a:a+8192]].to(dev))[0].cpu())
    net.train(); return torch.cat(out).numpy()*sd+mu
def r2(p,t): return float(1-((t-p)**2).sum()/((t-t.mean())**2).sum())
best=-9.0; best_ep=0
va=np.nonzero(sp==1)[0]; yn=y.numpy(); log=open('model/train.log','w'); t0=time.time()
print(f"device {dev} | parameters {sum(p.numel() for p in net.parameters())/1e6:.2f}M | train rows {len(tr)} | epochs {EP}",file=log,flush=True)
for ep in range(EP):
    perm=np.random.permutation(tr); tot=0
    for a in range(0,len(perm)-BS+1,BS):
        b=perm[a:a+BS]; p,c=net(tok[b].to(dev)); loss=nn.functional.huber_loss(p,((y[b]-mu)/sd).to(dev))+0.2*nn.functional.cross_entropy(c,sl[b].to(dev))
        opt.zero_grad(); loss.backward(); nn.utils.clip_grad_norm_(net.parameters(),1.0); opt.step(); sched.step(); tot+=float(loss)
    p=predict(va); sc=r2(p[slice_np[va]==2],yn[va][slice_np[va]==2])
    if ep==0 or sc>best: best=sc; torch.save(net.state_dict(),'model/level1_best.pt'); best_ep=ep+1
    print(f"epoch {ep+1:2}/{EP} loss {tot/(len(perm)//BS):.4f} | held-out R2 {r2(p,yn[va]):.4f} | within C {r2(p[slice_np[va]==2],yn[va][slice_np[va]==2]):+.4f} | {time.time()-t0:.0f}s",file=log,flush=True)
net.load_state_dict(torch.load('model/level1_best.pt')); print(f'best epoch by hardest-slice score: {best_ep} ({best:+.4f})',file=log,flush=True)
res={}
for s,nm in ((1,"random"),(2,"combos"),(3,"next_decade")):
    idx=np.nonzero(sp==s)[0]; p=predict(idx); res[nm]={"all":r2(p,yn[idx])}
    for i,k in enumerate("ABCD"):
        m=slice_np[idx]==i
        if m.sum()>100: res[nm]["within_"+k]=r2(p[m],yn[idx][m])
    np.save(f'model/pred_{nm}.npy',p.astype(np.float32))
json.dump(res,open('model/level1_metrics.json','w'),indent=1); torch.save(net.state_dict(),'model/level1.pt'); print("DONE",json.dumps(res),file=log,flush=True)
