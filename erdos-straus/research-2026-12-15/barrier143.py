"""A split that passes the bounded factor tests but forces a hit at shift 19."""
from math import gcd,prod,lcm
from sympy import primerange
from shared13 import ff,cert,reach,L
from trace143 import member,labels

def crt2(a,m,b,n):
    g=gcd(m,n)
    assert (b-a)%g==0
    t=((b-a)//g*pow(m//g,-1,n//g))%(n//g)
    return (a+t*m)%lcm(m,n),lcm(m,n)

H={3:(1,1),7:(2,2),11:(3,39),15:(8,16),19:(65,5),23:(6,6),
   27:(7,7),63:(4,52),71:(702,18),115:(1,13),123:(143,1)}
def entries(p):
    for q,(h,k) in H.items():
        yield q,0,h,(p+q)//4
        yield q,1,k,(p*q+1)//4

def build(F,G,d):
    # Lift of 3956401 mod L, with residues 17,1,1,1 mod 19,71,23,41.
    a,m=59052546001,22003990968960
    assert (a%L,a%128,a%19,a%71,a%23,a%41)==(3956401,81,17,1,1,1)
    polys=[(a,m)]
    for (q,i,h,w),(_,_,_,t) in zip(entries(a),entries(a+m)):
        assert w%h==0 and (t-w)%(h*q)==0
        polys.append((w//h,(t-w)//h))
    j,step=0,1
    for ell in primerange(2,1847):
        if ell==1597:continue
        r=next(r for r in range(ell) if all((x+y*r)%ell for x,y in polys))
        j,step=crt2(j,step,r,ell)
    A=F*G
    assert gcd(m*step,572*A*A)==572
    for c in range(1,100):
        if gcd(c,A)>1:continue
        p0=572*A*c-d
        if gcd(A,(p0+19)//(260*F))==gcd(A,(11*p0+1)//(156*G))==1:break
    else:raise AssertionError
    p,J=crt2(a+j*m,m*step,p0,572*A*A)
    assert gcd(p,J)==1 and p>0
    print('reduced progression, bits of step and C residue',J.bit_length(),c)
    return p,J

def verify(p,F,G,d,q0):
    A=F*G
    C,r=divmod(p+d,572*A)
    B=q0*C-A
    assert not r and C>0 and B>0 and 572*A*B==p*q0+1 and gcd(A,C)==1
    assert gcd(A,(p+19)//260)==F and gcd(A,(p*11+1)//156)==G
    prim=prod(primerange(2,1847))
    for q,i,h,w in entries(p):
        extra=F if (q,i)==(19,0) else G if (q,i)==(11,1) else 1
        r,rem=divmod(w,h*extra)
        assert not rem and gcd(r,prim*A)==1 and gcd(h,A)==1
        small=1597 if extra==F else 1
        for tail in ([extra//small,r],[extra*r//small]):
            parts=ff(h*small)+tail
            assert prod(parts)==w
            assert not reach(q,parts) & ({q-1} if i else {q-1,-p%q})
    # The next extracted prime gives F1 directly.
    a,b=5,13*1847
    C=(a+b)//19
    D,r=divmod(p+19,4*a*b)
    assert C==1264 and not r and D>0
    X,Y,Z=p*b*C*D,p*a*C*D,a*b*D
    assert 4*X*Y*Z==p*(X*Y+X*Z+Y*Z)

def main():
    cert(1597);cert(1847)
    F,G=member(35,1153,-51)
    assert F%19==13 and G%11==1
    d,q=labels(35,1153,F,G)
    print('n=-51, bits F,G',F.bit_length(),G.bit_length())
    assert [r for r in primerange(2,1848) if F%r==0]==[1597,1847]
    assert F%(1597*1597)!=0 and all(G%r for r in primerange(2,1848))
    p,m=build(F,G,d)
    for t in (p,p+m):verify(t,F,G,d,q)
    print('two representatives, 22 entries each, both ways of grouping the residual miss')
    print('F1 at 19 uses 5 and',13*1847)
    # The second extremal branch also distinguishes residue checks from factor checks.
    f,g=member(145,9,31)
    labels(145,9,f,g)
    assert f%19==g%11==1 and gcd(f*g,19*L)==1 and g%487==0
    assert (3*487+13)%11==0
    cert(487)
    print('v=145, n=31 hits 11 via 487')
    f,g=member(145,9,131)
    labels(145,9,f,g)
    assert f%19==g%11==1 and all(f*g%r for r in primerange(2,1848))
    cert(7853)
    assert f%7853==0 and (13+7853)%19==0
    print('v=145, n=131 passes through 1847, hits 19 via 7853, F,G bits',f.bit_length(),g.bit_length())
if __name__=='__main__':main()
