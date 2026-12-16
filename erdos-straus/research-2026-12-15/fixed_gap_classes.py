"""Exhaust the constant-pair test at the modulus forced by 27 and 31."""
from math import prod
from itertools import product
from functools import lru_cache
from sympy.ntheory.modular import crt
from prefix_exit import divs, ff
from collections import Counter

L=2160*7*11*23
G={1,2,4,8,16}
J={11*i%31 for i in G}
K={3,6,12,17,24}
QR={i*i%31 for i in range(1,31)}

def rows():
    for c,l,i,j in product([1,721,1441],[1,2,4],[2,6],[5,14]):
        if i==6 and (l==2 or c%27==19 or (l==1 and c!=1)):continue
        if i==2 and l==4:continue
        yield (c,l,i,j),int(crt([2160,7,11,23],[c,l,i,j])[0])

@lru_cache(None)
def kernels(a):
    return divs(prod(set(ff(a))))

def labels(p,M):
    # Both factors are units mod 4a. The smaller must be <=2a.
    for a in divs(M//4):
        f=-p%(4*a)
        q=-pow(p,-1,4*a)%(4*a)
        for flip,small in enumerate((f,q)):
            if small>2*a:continue
            for s in kernels(a):
                T=4*a*a//s+1
                if small*small>T:break
                if T%small:continue
                d,Q=(T//small,small) if flip else (small,T//small)
                assert (p+d)%(4*a)==0 and (p*Q+1)%(4*a)==0
                yield a,s,d,Q

def refine31(key,p):
    c,l,i,j=key
    # If N31 contains 7 (index 2), no negative factor is possible.
    allowed=G|J if i==2 else QR if l==4 else QR|J|K
    for r in sorted(allowed):
        P=p+L*((r-p)*pow(L,-1,31)%31)
        yield r,P

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    assert len(list(rows()))==18
    assert (308,77,31,159) in set(labels(1201,L))
    for key,p in rows():
        if list(labels(p,L)): print('base hit',key,p,list(labels(p,L)))
        trials=list(refine31(key,p))
        successes=[(r,ans) for r,P in trials if (ans:=next(labels(P,L*31),None))]
        print(key,p,'refined',len(trials),'hits',len(successes),successes[:2])
    # Independent check via H and all factors of 4H+1 rather than the two labels.
    from sympy import divisors
    for m,P in [(L,[a for _,a in rows()]), (31*L,[a for k,p in rows() for r,a in refine31(k,p)])]:
        table={}
        for h in divs((m//4)**2):
            w=prod(t**((e+1)//2) for t,e in Counter(ff(h)).items())
            index=table.setdefault(w,set())
            for d in divisors(4*h+1):
                if d%4==3:index.add(-d%(4*w))
        found={a for a in P if any(a%(4*w) in S for w,S in table.items())}
        assert found=={a for a in P if next(labels(a,m),None)}
        assert len(found)==(0 if m==L else 59)
        print('modulus',m,'rows',len(P),'hit',len(found),'remaining',len(P)-len(found))
