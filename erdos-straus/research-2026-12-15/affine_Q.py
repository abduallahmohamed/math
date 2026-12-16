"""A short exact certificate against any Q multiple of (35p+8)/13.
The full small-label replay provides a separate check of the bounds."""
from math import isqrt
from promotion import lucas
from monotone_seed import check,info,step

def direct(p,D,nu):
    def bound(f):return (p+f)**2//(4*(f*D-1))
    assert bound(3)<D
    f=3
    while f<p and bound(f)>=nu:
        y=(-4*((p+f)//4)**2)%D
        assert y<nu or y>bound(f)
        f+=4
    print('direct: labels checked, last f, next bound',(f-3)//4,f-4,bound(f))

def short(p,D,u,v,h,nu,lo,F):
    assert h*D==u*p+v and D>p and 3<lo<F<p and u*lo>v
    def B(f):return (p+f)**2//(4*(f*D-1))
    J0=(h*(2*v-h*D)-2*u*h-1)%(4*u)+1
    # Strict upper estimate at the two endpoints, without rounding.
    for f in (3,lo):
        assert (J0*D-(u*f-v)**2)*(f*D-1)>u*u*(p+f)**2
    C=4*u*u*B(lo)
    Jmax=((u*F-v)**2+C)//D
    print('short: J0, Jmax, C, wmax',J0,Jmax,C,B(F))
    mid=[]; tail=[]
    for J in range(J0,Jmax+1,4*u):
        assert J*D>C
        low=isqrt(J*D-C-1)+1
        for f in range(max(lo+1,(low+v+u-1)//u),min(F,(isqrt(J*D-1)+v)//u)+1):
            if f%4==3:
                mid.append((J,f))
                assert not (nu<=(-4*((p+f)//4)**2)%D<=B(f))
    for w in range(nu,B(F)+1):
        n=D*w*(D*w-p)
        g=isqrt(n-1)
        assert n-(g-1)**2>w
        f=2*D*w-p-2*g
        if F<f<p and f%4==3:
            tail.append((w,f))
            assert n-g*g>w
    print('middle J tested, candidate labels, surviving pairs',len(range(J0,Jmax+1,4*u)),len(mid),0)
    print('tail products, candidate labels, surviving pairs',B(F)-nu+1,len(tail),0)
    return mid
p=1093849681
D=2944979911
lucas(p);lucas(D)
nu=next(r for r in range(2,p) if pow(r,p//2,p)==p-1)
assert nu==13
short(p,D,35,8,13,nu,18000,200000)
direct(p,D,nu)
# Positive control for the same discriminant/residue checks on a different input.
p=73
f,Q=7,3
N,M,H,e,R=info(p,f,Q);Y=N*N//H
assert Y==80 and Q==3 and not e
w=Y
n=Q*w*(Q*w-p)
assert n-((2*Q*w-p-f)//2)**2==Y
assert (-4*N*N-Y)%Q==0
check(p,f,Q)
