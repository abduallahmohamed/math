"""Algebraic witnesses and checks on the bounds with divisors d=n*y."""
from sympy import Symbol, Poly, expand, QQ
from closure_check import witness, cert, divs
from positive_return import parents

def verify(p,r,s,i,f,y):
    n=r*s-1
    A,C=parents(r,s)[i]
    a=p//n
    assert p%n==r and p%24==1 and r%4==s%4==2 and pow(n,p//2,p)==p-1
    z,e=divmod(A*p+C,n*y)
    assert e==0
    if f==1:witness(p,C,A,n*y,1)
    else:witness(p,A,C,n*y,2)
    if i==0:
        if f==1:assert y>=(s-1)*(r-1)
        else:assert z>=C-1
    elif i==1:
        if f==1:
            assert y>=(s-1)*(r-1) and z>=A-1
            return
        t=r-1
        h=(s*(y+a)+r)//A
        v=(h+r)//s
        k=((a+v)*z-a)//t
        M=v*k*h-a*(a+v)
        assert h*A==s*(y+a)+r and v*s==h+r and v%4==0
        assert k*t==(a+v)*z-a and h*z==a*s+1+k
        assert M*t==a*a*h+(a+v)*(a+v+v*k)>0
        assert ((a+r*t)*z+t)%A==((a*s*s+s+1)*z+s)%A==0
    elif f==1:
        j=(z+C)//A
        H=((A+C)*y+1)//(A*C)
        b=H*z-a
        assert j*A==z+C and b*C==a*A+1+j
        assert (b*j-a)*(A+C)==H*z*z+(j+1)**2
    else:
        J=(z+A)//C
        K=(1+z*(a+1)+J)//A
        L=a+y
        d=(L*A+(L+1)*C+1)//(A*C)
        assert J*C==z+A and (K*C-1)*A==C+((a+1)*C+1)*z
        assert (d*A-L-1)*(d*C-L)==L*(L+1)+d

def families():
    x=Symbol('x')
    def prove(tag,a,r,s,y,i,f,l,expected):
        n=r*s-1
        p=expand(a*n+r)
        A,C=parents(r,s)[i]
        deg={'reverse':5,'middle':7,'endpoint':9}[tag]
        P=Poly(p,x,domain=QQ)
        assert P.degree()==deg and Poly(n,x).degree()==deg-1
        assert Poly(P.clear_denoms(convert=True)[1],x,modulus=l).is_irreducible
        assert int(P.LC())%l!=0 and P.LC().is_Integer
        for expr,m,u in [(r,4,2),(s,4,2),(p,24,1)]:
            c=Poly(expr,x).all_coeffs()
            assert all(t.is_Integer and t%m==0 for t in c[:-1]) and c[-1]%m==u
        for expr in [(A*p+C)/(n*y),(n*y+(1 if f==1 else p))/(4*A*C)]:
            coeff=Poly(expr.cancel(),x).all_coeffs()
            assert all(t.is_Integer for t in coeff)
        p0,r0,s0,y0=[int(expr.subs(x,0)) for expr in (p,r,s,y)]
        assert p0==expected and p0>deg and P.LC()%p0!=0
        cert(p0)
        verify(p0,r0,s0,i,f,y0)
        print(tag,'degree',deg,'irreducible modulo',l,'initial p,r,s,y',p0,r0,s0,y0)
    z=610+192*x
    a=(21*z-2)/8
    A=(3*z**2+2*z+64)/16
    C=7*A-z
    y=(63*z*z+36*z+1340)/128
    prove('reverse',a,C+1,A+1,y,2,1,67,54610318456633)
    a=113+24*1024*x
    y=(a*a+a+2)/4
    C=(a+y+4)/2
    A=((a+y+1)*C+1)/4
    prove('middle',a,C+1,A+1,y,2,2,5,262595627857)
    a=29+24*5040*x
    h=(a*(a+12)+35)/12
    t=(a*a*h+(a+12)*(a+24))/35
    s=(h+t+1)/12
    y=h*t-a-12
    prove('endpoint',a,t+1,s,y,1,2,29,15895993)

def controls():
    # Exercise every orientation and both membership outcomes at each parent.
    from sympy import primerange
    seen=set()
    for p in primerange(73,60000):
        if p%24!=1:continue
        for r in range(2,31,4):
            for s in range(2,31,4):
                n=r*s-1
                if n>=p or p%n!=r:continue
                for i,(A,C) in enumerate(parents(r,s)):
                    for f in [1,2]:
                        for y in divs((p*A+C)//n):
                            ok=(n*y+(1 if f==1 else p))%(4*A*C)==0
                            if ok:verify(p,r,s,i,f,y)
                            if y>1:seen.add((i,f,ok))
                if len(seen)==12:
                    print('All 12 positive/negative controls for proper multiples reached by p =',p)
                    return
    raise AssertionError(seen)
if __name__=='__main__':
    families()
    controls()
