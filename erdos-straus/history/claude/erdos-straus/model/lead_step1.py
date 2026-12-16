"""Step 1 of the lead hunt, on a saved checkpoint.
 surprise(n) = log(true depth) - model's predicted log depth          (how much deeper than the model expected)
 Questions:  (a) do the most surprising hard cases sit together in the model's embedding space?
             (b) do they share remainders (token enrichment)?
 Hard cases used: next-decade survivors (never used in training) and the held-out part of slice C."""
import numpy as np, torch, torch.nn as nn, time, json
torch.set_num_threads(2); rng=np.random.default_rng(0)
d=np.load('model/data.npz'); mods=d['mods']; off=np.concatenate([[0],np.cumsum(mods)[:-1]]); V=int(mods.sum()); T=len(mods)
y=d['y']; sp=d['split']; sl=d['slice']; tok=d['tok'].astype(np.int64); n=d['n']; mu,sd=float(y[sp==0].mean()),float(y[sp==0].std())
class Net(nn.Module):
    def __init__(s,dm=128,layers=4,heads=4):
        super().__init__(); s.emb=nn.Embedding(V,dm); s.pos=nn.Parameter(torch.zeros(T,dm)); s.cls=nn.Parameter(torch.zeros(1,1,dm))
        s.enc=nn.TransformerEncoder(nn.TransformerEncoderLayer(dm,heads,dm*2,dropout=0.1,batch_first=True,norm_first=True),layers,enable_nested_tensor=False)
        s.norm=nn.LayerNorm(dm); s.reg=nn.Linear(dm,1); s.clf=nn.Linear(dm,3)
    def forward(s,t):
        x=s.emb(t)+s.pos; x=torch.cat([s.cls.expand(len(t),-1,-1),x],1); z=s.norm(s.enc(x)[:,0]); return s.reg(z).squeeze(-1),z
net=Net(); net.load_state_dict(torch.load('model/level1_step1.pt',map_location='cpu')); net.eval()
def run(idx):
    P=[];Z=[]
    with torch.no_grad():
        for a in range(0,len(idx),2048):
            p,z=net(torch.tensor(tok[idx[a:a+2048]]+off[None,:])); P.append(p.numpy()*sd+mu); Z.append(z.numpy())
    return np.concatenate(P),np.concatenate(Z)
hardD=np.nonzero(sp==3)[0]; hardC=np.nonzero((sl==2)&(sp!=0))[0]
deep=hardD[y[hardD]>np.log(3000)]; pick=np.unique(np.concatenate([rng.choice(hardD,60000,replace=False),deep,hardC]))
easy=np.concatenate([rng.choice(np.nonzero((sp==1)&(sl==i))[0],4000,replace=False) for i in (0,1)])
t0=time.time(); pH,zH=run(pick); pE,zE=run(easy); print(f"embedded {len(pick)} unseen hard cases and {len(easy)} easier ones in {time.time()-t0:.0f}s")
yH=y[pick]; res=yH-pH; print(f"hard cases: model explains {1-((yH-pH)**2).sum()/((yH-yH.mean())**2).sum():+.3f} of log-depth variance; surprise spread (std) {res.std():.3f}")
order=np.argsort(-res); K=500; top=order[:K]
print("\ntop 8 leads (most surprising):")
for i in top[:8]: print(f"   n = {int(n[pick[i]]):>22,}   true depth {int(round(np.exp(yH[i]))):6}   predicted {np.exp(pH[i]):7.0f}   {np.exp(res[i]):5.1f}x deeper than expected")
# (a) clustering in embedding space
Zn=zH/np.linalg.norm(zH,axis=1,keepdims=True)
def meancos(ix): S=Zn[ix]@Zn[ix].T; return (S.sum()-len(ix))/(len(ix)*(len(ix)-1))
null=np.array([meancos(rng.choice(len(pick),K,replace=False)) for _ in range(200)]); obs=meancos(top)
print(f"\n(a) mean similarity among the {K} most surprising: {obs:.4f}   | among random groups of {K}: {null.mean():.4f} +- {null.std():.4f}   -> {(obs-null.mean())/null.std():+.1f} standard deviations")
istop=np.zeros(len(pick),bool); istop[order[:len(pick)//20]]=True          # top 5 %
S=Zn[top[:300]]@Zn.T; nn_idx=np.argsort(-S,axis=1)[:,1:21]; purity=istop[nn_idx].mean()
print(f"    neighbours of a top lead that are themselves in the top 5%: {100*purity:.1f}%  (5.0% if leads were scattered at random)")
# matched comparison: same test for numbers of similar PREDICTED depth, to separate 'model thinks it is hard' from 'surprise'
# (b) token enrichment on all hard cases, by true depth (top 1 %)
allH=np.nonzero((sl>=2))[0]; yy=y[allH]; cut=np.quantile(yy,0.99); tp=yy>=cut; zs=[]
for j,m in enumerate(mods):
    c_all=np.bincount(tok[allH,j],minlength=m).astype(float); c_top=np.bincount(tok[allH[tp],j],minlength=m).astype(float)
    p=c_all/len(allH); e=p*tp.sum(); z=(c_top-e)/np.sqrt(np.maximum(e*(1-p),1e-9)); 
    for r in range(m):
        if c_all[r]>200: zs.append((float(z[r]),int(m),r,int(c_top[r]),float(e[r])))
zs.sort(reverse=True); nt=len(zs)
print(f"\n(b) remainder enrichment among the deepest 1% of all {len(allH)} hard cases ({int(tp.sum())} numbers); {nt} (modulus, remainder) pairs tested; chance alone gives |z| up to about 4")
for z,m,r,c,e in zs[:6]: print(f"   n mod {m:3} = {r:3}:  seen {c:4}, expected {e:6.1f}   z = {z:+.1f}")
print("   most depleted:"); 
for z,m,r,c,e in zs[-3:]: print(f"   n mod {m:3} = {r:3}:  seen {c:4}, expected {e:6.1f}   z = {z:+.1f}")
print(f"   pairs beyond |z| > 4: {sum(abs(z[0])>4 for z in zs)}")
json.dump({"top":[int(n[pick[i]]) for i in top[:200]]},open('model/leads_step1.json','w'))
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
Zall=np.concatenate([zE,zH]); mean=Zall.mean(0); U,Sg,Vt=np.linalg.svd(Zall[rng.choice(len(Zall),20000,replace=False)]-mean,full_matrices=False); proj=lambda Z:(Z-mean)@Vt[:2].T
pe,ph=proj(zE),proj(zH); fig,ax=plt.subplots(2,2,figsize=(14,11))
ax[0,0].scatter(pe[:4000,0],pe[:4000,1],s=3,c="#257de0",label="ordinary",alpha=.5); ax[0,0].scatter(pe[4000:,0],pe[4000:,1],s=3,c="#00b894",label="medium",alpha=.5)
sub=rng.choice(len(ph),6000,replace=False); ax[0,0].scatter(ph[sub,0],ph[sub,1],s=3,c="#f47230",label="hard",alpha=.5); ax[0,0].legend(markerscale=4); ax[0,0].set_title("Embedding space (2-D view): the three kinds of number")
h2=proj(zH); mh=zH.mean(0); Uh,Sh,Vh=np.linalg.svd(zH[rng.choice(len(zH),20000,replace=False)]-mh,full_matrices=False); hh=(zH-mh)@Vh[:2].T
sc=ax[0,1].scatter(hh[sub,0],hh[sub,1],s=4,c=yH[sub],cmap="Blues",alpha=.8); plt.colorbar(sc,ax=ax[0,1],label="log true depth")
ax[0,1].scatter(hh[top,0],hh[top,1],s=14,facecolors="none",edgecolors="#f47230",linewidths=.8,label=f"{K} most surprising"); ax[0,1].legend(); ax[0,1].set_title("Hard cases only (own 2-D view): where do the leads sit?")
allp=np.concatenate([pE,pH]); allt=np.concatenate([y[easy],yH]); s2=rng.choice(len(allp),12000,replace=False)
ax[1,0].scatter(np.exp(allt[s2]),np.exp(allp[s2]),s=3,alpha=.35,c="#257de0"); ax[1,0].plot([2,2e4],[2,2e4],c="#888",lw=1); ax[1,0].set_xscale("log"); ax[1,0].set_yscale("log"); ax[1,0].set_xlabel("true depth"); ax[1,0].set_ylabel("predicted depth"); ax[1,0].set_title("Prediction vs truth on unseen numbers")
ax[1,1].hist(res,bins=120,color="#257de0"); ax[1,1].axvline(res[top[-1]],c="#f47230",ls="--"); ax[1,1].set_yscale("log"); ax[1,1].set_xlabel("surprise = log(true depth / predicted depth)"); ax[1,1].set_title(f"Surprise of hard cases; right of the line = {K} leads")
plt.tight_layout(); plt.savefig('model/step1.png',dpi=105); print("saved model/step1.png")
