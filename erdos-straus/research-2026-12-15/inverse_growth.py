"""Exact control cases for the positive-index and negative-index bounds."""
from math import gcd
from sympy import Poly,Symbol,expand
from closure_check import witness,cert
from mutual_inverse import inverse_data

def branch(p,U,q,A,B,C,D):
    cert(p)
    assert p%24==1 and 1<U<p and U%4==2
    alpha,beta,c,K,J=inverse_data(p,U)
    assert c==2 and K%2==J%2==1 and alpha%4==beta%4==1
    assert U%8==6
    d=4*A*C*D-p
    assert d>0 and q*C==A+B and q*d==4*A*A*D+1
    assert witness(p,A,C,d,2)[0]==(2,A,B,C,D,q)
    assert pow(D,p//2,p)==p-1
    V=gcd(U,2*A*D)
    g,L=U//V,2*A*D//V
    assert U<4*g**3*L**6 and V**9<4*U*U*(2*A*D)**6
    if V*V<=2*U+1:return 'small'
    a,b=alpha%V,beta%V
    k=(a*b-1)//V
    i,j=d//V,q//V
    assert a*b==1+k*V and 0<=k<=2*g and d==a+i*V and q==b+j*V
    assert max(i,j)>0
    if i*j==0:
        if j==0:i,j,a,b=j,i,b,a
        assert i==0 and k>=1 and b<=2*g-1
        assert (L*L*b-k*D*j)*a==L*L+k*k*D
        assert V<L**2*(b*b+b)
        return 'one'
    z=L*L-D*i*j
    assert z>0 and V*z==D*(k+i*b+j*a)
    X,Y=z*a-k*D*i,z*b-k*D*j
    assert min(X,Y)>0 and X*Y==z*z+k*k*D*L*L
    assert V*z*z==D*(k*(2*L*L-z)+j*X+i*Y)
    return 'both'

def family():
    x,t=Symbol('x'),Symbol('t')
    L=50+54000*x
    D=(L**2-10)/3
    a=(L**2+5)/5
    b=(L**4+5*L**2-75)/225
    U=(a*b-1)/2
    A=L*(L**4+20*L**2+150)/1500
    C=4+12*A*t
    K=2*L*C-3
    p=U*K-a
    J=K*b-2
    d,q=a+3*U,b+U
    B=q*C-A
    n=(p-J)/2
    for expr in (2*A*D-L*U,d*q-1-4*A*A*D,2*L*B-J-p,
                 p*q+1-4*A*B*D,J*(U-b)-1-2*b*n,p-J-2*n):
        assert expand(expr)==0
    for f,m,v in [(D,1,0),(a,8,5),(b,8,1),(A,2,1),(U,8,6),(p,24,1),
                  (J,8,3),(n,4,3),(((d+1)/L).cancel(),1,0)]:
        P=Poly(f,x,t)
        assert all(coef.is_Integer for coef in P.coeffs())
        assert all(coef%m==0 for powers,coef in P.terms() if any(powers))
        assert P.nth(0,0)%m==v
    assert Poly(U,x).degree()==6
    for t0 in [2]:
        vals=[int(e.subs({x:0,t:t0})) for e in (p,U,q,A,B,C,D,n,J,b,K)]
        p0,u,q0,A0,B0,C0,D0,n0,r,b0,K0=vals
        assert gcd(A0,B0)==1 and gcd(A0,C0)==1
        assert branch(*vals[:7])=='both'
        assert (p0%n0,pow(p0,-1,n0))==(r,u-b0) and p0//n0==2
        assert pow(n0,p0//2,p0)==p0-1
        assert (r*(u-b0)-1)//n0==2*b0
        assert (J+p).subs({x:0,t:t0})==100*B0 and (J+1).subs({x:0,t:t0})!=100*B0
        print('sharp family p,U,q,A,B,C,D,n,r,beta,K',vals)
        print('denominators',witness(p0,A0,C0,4*A0*C0*D0-p0,2)[1])

def positive():
    for p,n in [(769,23),(3793,179),(27361,479)]:
        cert(p)
        r,s=p%n,pow(p,-1,n)
        h=(r*s-1)//n
        m=(h+1)//4
        A,C=m+1,2*m+1
        assert 2*n==h*h+8*h+13 and pow(n,p//2,p)==p-1
        print('F1 equality p,n,h',p,n,h,witness(p,C,A,n,1)[0])
    for p,n,A,C in [(25321,59,5,9),(71809,59,1,53),(34640233,195707,2081,93)]:
        cert(p)
        (_,_,_,_,D,_),_=witness(p,A,C,n,2)
        a,r=divmod(p,n)
        s=pow(p,-1,n)
        h=(r*s-1)//n
        k,l=(r*A+C)//n,(A+s*C)//n
        y,z=(r*r+4*D*C*C)//n,(1+4*D*A*A)//n
        lam=4*D*k*l-(a+1)*h
        assert n*y==r*r+4*D*C*C and n*z==1+4*D*A*A
        assert lam*r==h*y+4*D*k*k and lam*s==h*z+4*D*l*l+h*h
        print('F2 p,n,lambda',p,n,lam)

if __name__=='__main__':
    positive()
    for kind,row in [('small',(193,22,3,1,5,2,29)),('both',(409,22,71,5,66,1,22)),
                     ('one',(577,222,79,2,77,1,74))]:
        assert branch(*row)==kind
        print('lift control',kind,row)
    family()
