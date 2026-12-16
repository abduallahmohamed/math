"""Search with bounded |ub-vk|. This covers existing exits and does not prove existence."""
from paired_height import rows,check,divs,isqrt
from math import gcd
from itertools import product

def directions(L):
    def visit(a,b,c,d):
        assert a*d-b*c==1
        u,v=a+c,b+d
        if u*v<=L:
            yield from visit(a,b,u,v)
            yield u,v
            yield from visit(u,v,c,d)
    return [(1,0),*visit(1,0,0,1),(0,1)]

def cutoff(p,s,q,L):
    j=L+1
    v=p//(2*s*j)
    if q>j:v=min(v,(p*q+1)//(4*s*j*(q-j)))
    return isqrt(v)

def enum(p,s,q,L):
    cap=cutoff(p,s,q,L)
    out={(f,Q,b,k) for _,_,f,Q,b,k in rows(p,s,q,cap)}
    for u,v in directions(L)[1:-1]:
        for d in range(cap+1):
            T=(u+v*p)**2+4*s*d*d
            for f in divs(T):
                if f>=p or (p+f)%(4*s):continue
                sq=d*d+u*v*((p+f)//s)
                z=isqrt(sq)
                if z*z!=sq:continue
                for t in {d,-d}:
                    if (z+t)%(2*u) or (z-t)%(2*v):continue
                    b,k=(z+t)//(2*u),(z-t)//(2*v)
                    assert b*k*4*s==p+f and u*b-v*k==t
                    Q,r=divmod(4*s*b*b+1,f)
                    if r or Q<q:continue
                    check(p,f,Q)
                    out.add((f,Q,b,k))
    return out

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for L in [1,2,3,6,12]:
        R=directions(L)
        assert set(R)=={(u,v) for u,v in product(range(L+1),repeat=2) if u*v<=L and gcd(u,v)==1}
        for b,k in product(range(1,60),repeat=2):
            m=min(abs(u*b-v*k) for u,v in R)
            assert b*k>=(L+1)*m*m
        print('L,number of rays',L,len(R))
    for p,s,q in [(241,7,23),(313,7,11),(457,11,31),(1201,1,3),(3049,11,3),(20521,29,3),(555361,11,3)]:
        old={(f,Q,b,k) for _,_,f,Q,b,k in rows(p,s,q)}
        for L in [1,2,6]:
            assert enum(p,s,q,L)==old
        print('p s q hits',p,s,q,len(old))
    for s,q in [(11,27),(23,87)]:
        p=9264103016401
        print('p,s,q,cap L=0,1,2,6,12',p,s,q,[cutoff(p,s,q,L) for L in [0,1,2,6,12]])
