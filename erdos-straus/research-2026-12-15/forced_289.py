"""Fixed ordinary pairs on the congruence classes of the 71 double miss."""
from mordell_289 import residues,L,div
from families import _crt
from math import gcd,prod
from collections import Counter
from sympy import factorint
from functools import lru_cache

@lru_cache(None)
def cosets():
    old=6*L*23
    out=[]
    for u in sorted(residues()):
        if u%9!=1:continue
        v=next(u+old*j for j in range(3) if (u+old*j)%27==1)
        for b in (17,46):out.append(_crt(v,old*3,b,71))
    return old*3*71,tuple(out)

@lru_cache(None)
def steps(G):
    return [(g,div(prod(factorint(g)))) for g in div(G//4) if g%23==0 or g%71==0 or g%29==0]

def cover(G,A):
    # If h | N^2 on an entire progression, then h | (G/4)^2.
    # Set g=prod l^ceil(v_l(h)/2); h=g^2/k for k | rad(g).
    # The smaller label is < 2g+1; its residue mod 4g specifies it uniquely.
    left={p:(p,pow(p,-1,G)) for p in A}
    found={}
    for g,K in steps(G):
        if not left:break
        u=4*g*g
        cache={}
        for p,roots in list(left.items()):
            for i,v in enumerate(roots):
                d=-v%(4*g)
                if d>2*g:continue
                if d not in cache:
                    rem=-u%d
                    cache[d]=0
                    for k in K:
                        if k*(d*d-1)>u:break
                        if k%d==rem:
                            cache[d]=(u//k+1)//d
                            break
                if cache[d]:
                    f,Q=(d,cache[d])[::1-2*i]
                    h=(f*Q-1)//4
                    assert f%4==Q%4==3 and gcd((p+f)//4,G//4)**2%h==0
                    found[p]=f,Q
                    del left[p]
                    break
    return found,sorted(left)
if __name__=='__main__':
    G,A=cosets()
    print(G,len(A),len(steps(G)),flush=True)
    F,U=cover(G,A)
    print('base',len(F),len(U),Counter((p%71,p%23) for p in U),flush=True)
    print('top',Counter(F.values()).most_common(15),flush=True)
    R=[_crt(p,G,3,29) for p in A if p%71==17 and p%19==17]
    H,V=cover(29*G,R)
    print('r2',len(H),len(V),Counter(H.values()),flush=True)
    print('r2 residual',[(p%11,p%13,p%17) for p in V],flush=True)

def lift551(G,A):
    # Z mod 551 fixes p mod 19 and 29. Only the N orientation varies.
    B=14910
    T={-pow(4*h,-1,551)%551 for h in div(B*B)}
    rows=[r for r in range(1,551) if gcd(r,551)==1 and pow(4*B*r,9,19)==1
          and r not in T and r*r%551 not in T]
    assert len(rows)==95
    return [_crt(p,G,4*B*r%29,29) for r in rows for p in A
            if p%71==17 and p%19==4*B*r%19]

if __name__=='__main__':
    B=lift551(G,A)
    assert len(B)==len(set(B))==7956
    hits={p:F[p%G] for p in B if p%G in F}
    added,left=cover(G*29,[p for p in B if p not in hits])
    print('N551 after intact filter',len(B),'already closed',len(hits),'additional',len(added),'left',len(left),flush=True)
    print('remaining by p mod23 and mod13',sorted(Counter((p%23,p%13) for p in left).items()))
