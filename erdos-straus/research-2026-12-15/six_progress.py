"""Refine the six mixed catalogues and verify direct family proofs."""
from mixed_six import C,P,E,L,allowed,old,prod,json,Path,Counter
from mordell_hybrid import div,catalogue
from sympy.ntheory.modular import solve_congruence
from math import gcd
from least43gap import check,info,step
from shared13 import cert
from itertools import product
G=6*L
# Extra fixed pairs for family 1. The final two residues are for p=2,10 mod19.
rules=[(47,1539,9,4,7),(55,182476,49,43,8),(47,27436,361,192,314),
       (55,336091,361,306,105),(47,2432,64,49,17),(55,19456,128,73,121)]
def fixed():
    for q,h,b,x,y in rules:
        for u,v in [(2,x),(10,y)]:
            p,m=map(int,solve_congruence((1,840),(u,19),(v,b)))
            i,rem=divmod(4*h+1,q)
            f,Q=(q,i) if (u==10)==(q==47) else (i,q)
            assert not rem and gcd((p+f)//4,m//4)**2%h==0
            check(p,f,Q)
    for u in (2,10):
        n=0
        for r,s,t,w in product(range(1,128,8),(1,4,7),range(1,49,7),range(u,361,19)):
            if any({9:s,49:t,361:w,64:r%64,128:r}[b]==(x if u==2 else y) for _,_,b,x,y in rules):n+=1
        assert n==3732
def lifted():
    # A map from class and its old base misses to the surviving lifts mod 6L.
    extra=[(m,catalogue(m)[0]) for m in div(G) if L%m!=0 and catalogue(m)[0]]
    out={}
    for a in C:
        reduced=[]
        for b in old[str(a)]['baseMiss']:
            for p in range(b,G,L):
                if not any(p%m in T for m,T in extra):reduced.append(p)
        out[a]=reduced
    return out

def count(A):
    result={}
    for a in C:
        n=refined=0
        ex=Counter()
        for p in A[a]:
            masks={q:allowed(a,p,q) for q in E}
            v=prod(map(len,masks.values()))
            n+=v
            k=8*7*19
            if a==1 and p%19 in (2,10):
                if p%9==(4 if p%19==2 else 7):k=0
                else:
                    x,y=(49,73) if p%19==2 else (17,121)
                    k=sum(j%64!=x and j!=y for j in range(p%16,128,16))*6*17
            refined+=v*k
            for r in P:
                if pow(p,r//2,r)==r-1:ex[r]+=v
        assert sum(all(pow(p,t//2,t)==1 for t in P) for p in A[a])==12960
        result[a]=[len(A[a]),n,refined]
        print('family',a,'base lifts left',len(A[a]),'mixed remaining',n,'after fixed rules',refined,'base nonsquares by prime',sorted(ex.items()))
    assert all(pow(p,6,13)==1 for p in A[121])
    assert all(p%11==2 and p%13==12 for p in A[121] if pow(p,5,11)!=1)
    return result
def proof121():
    # Base catalogue proves all but ten classes for nonsquares mod 13.
    base=[x for x in old['121']['baseMiss'] if pow(x,6,13)==12]
    assert len(base)==10 and all((x%13,x%11)==(2,2) for x in base)
    tags=Counter()
    for x in base:
        for p in range(x,G,L):
            if p%16==9:f,n,h,i=39,20,16,1
            elif p%9==1:f,n,h,i=63,52,2,1
            elif p%9==4:f,n,h,i=63,52,26,2
            else:f,n,h,i=11,117,13,1
            assert G%(4*n*f)==0 and (p+f)%(4*n)==0 and n*n%h==0
            for a in (p,p+G):
                t=(a+f)//(4*n)
                Q,rem=divmod(4*h*t**i+1,f)
                assert not rem
                check(a,f,Q)
            tags[f,n,h,i]+=1
    print('121 lifts',sorted(tags.items()))
def joint():
    for q,g in [(31,10),(47,42),(59,105)]:
        ordinary={-pow(4*h,-1,q)%q for h in div(g*g)}
        f1={-g*pow(h,-1,q)%q for h in div(g*g)}
        ns={x for x in range(1,q) if pow(x,q//2,q)==q-1}
        assert ordinary|f1==ns
        print('row',q,g,'F1 repairs',sorted(ns-ordinary))
    for a in C:
        assert (a+2)%3==(2*a+1)%3==0
        assert {1,3,5,7}-{1,3}=={r for r in (1,3,5,7) if 7 in {r,3*r%8}}
    assert (2*121+3)%35==0 and {d%24 for d in div(35)}=={1,5,7,11}
    for p in (12241,8929):
        cert(p)
        t=(p+87)//184
        q=(92*t*t+1)//87
        assert info(p,179,q+92)[3] and step(p,(179,q+92),23,1)==(87,q)
        check(p,87,q)
    assert {b for b in range(23) if (77-12*14*b)%23==0}=={11}
    assert pow(10,-1,23)*(-1)%23==16
    assert (48*14-77-43)%23==0
if __name__=='__main__':
    fixed()
    proof121()
    joint()
    A=lifted()
    summary=count(A)
    print('universe per row',6*prod(t-1 for t in P+E))
    print('total remaining',sum(v[1] for v in summary.values()))
    from mixed_six import restrictions
    mixed={q:{t:{a:{i:sorted(v) for i,v in rows.items()} for a,rows in restrictions(q,t).items()} for t in P} for q in E}
    Path('six_progress.json').write_text(json.dumps(dict(counts=summary,base=A,mixed=mixed,fixed=rules),separators=(',',':'))+'\n')
