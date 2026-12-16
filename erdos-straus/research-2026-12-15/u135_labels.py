"""Verify the identities and finite exceptions in the label obstruction."""
from math import gcd
from sympy import symbols,expand,divisors
from least43gap import check
from shared13 import cert
from fractions import Fraction
r,t,Q,d,C,j,l,a,Y,x,y,b,s,z=symbols('r t Q d C j l a Y x y b s z')
def zero(v):assert expand(v)==0
# f=t r, 4Y=l r-d².
E=(l*r-d*d)*(r*t*Q-1)-((C+t)*r-d)**2
zero((l*t*Q-(C+t)**2)*(r*t*Q-1)-(d*t*Q-C-t)**2-t*Q*E/r)
# The swapped row j, with j+d²Q=2d+br.
F=(l*r-d*d)*(j*b*r-(j-d)**2)-d*d*(C*r+j-d)**2
zero((l*j*b-C*C*d*d)*(l*r-d*d)-(l*(j-d)+C*d*d)**2-l*F/r)
# Q=a r. Here C is allowed to include the factor removed from R.
P=C*(x+y-d)**2-4*Y*(a*x*y-C)
zero(P-P.subs(y,(4*a*Y/C-2)*x+2*d-y))
zero(P.subs(y,x)-C*((4-4*a*Y/C)*x**2-4*d*x+d*d+4*Y))
N=C*(b*d*d+4*Y*(b-C))
zero(((b-C)*s+C*d)**2-b*(b-C)*z*z-N+
     (b-C)*(C*(s-d)**2-b*(s*s-z*z)+4*C*Y))
for C,d in [(4544,135),(384,71)]:
    for p in [676921,1767481]:
        assert 2453760%(2*C)==0 and 2453760%d==0
        R,rem=divmod(p+d,C)
        assert rem==0 and R%2==1 and (d==71 or (R%4==1 and 2453760%(4*C)==0))
        assert not [j for j in range(3,d,4) if (d-j)*(p+j)%d==0]
    # aY=C parabolic whole-factor case.
    for a in divisors(C):
        if a%2==0 or (d==135 and a*R%4!=3):continue
        Y=C//a
        assert all((m*m+Y)%d for m in range(d))
        print('parabola excluded',d,a,Y)
    # For any divisor r|R. Rational exceptional pair must be integral
    # and xy Q=p+d, x+y=d. Its 2-part is the full 2-part of C.
    assert not [x for x in range(1,d) if (C*R)%(x*(d-x))==0 and
                C*R//(x*(d-x))%4==3]
    pairs=[(x,d-x) for x in range(1,d//2+1) if (x*(d-x)&-(x*(d-x)))==(C&-C)]
    assert pairs==([(64,71)] if d==135 else [])
    if pairs:assert C==64*71 and R%4==1
    print('exceptional pairs before Q mod 4',d,pairs)
# Legal hyperbolic controls for the conic only, not a simultaneous miss.
for C,d,r,a,f in [(4544,135,1,7,735),(384,71,7,1,23)]:
    p=C*r-d
    cert(p)
    Q=a*r
    check(p,f,Q)
    Y=((p+f)//4)**2//((f*Q-1)//4)
    b=a*Y
    s,z=f+C*r,C*r-f
    assert b>C and ((b-C)*s+C*d)**2-b*(b-C)*z*z==C*(b*d*d+4*Y*(b-C))
    x,y=Fraction(f),Fraction(C*r)
    T=Fraction(4*b,C)-2
    k=0
    while True:
        assert C*(x+y-d)**2==4*Y*(a*x*y-C)
        assert C**k%x.denominator==C**k%y.denominator==0
        v=T*x+2*d-y
        assert v>0
        if v>=x:break
        assert y>(T-1)*x
        x,y=v,x
        k+=1
    assert k>0 and (T-2)*x*x+4*d*x<=d*d+4*Y
    print('control',p,'steps',k,'min',x,'neighbors',y,v)
