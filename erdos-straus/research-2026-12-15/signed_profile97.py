from signed_escape43 import w,D
from sympy import divisors
from math import gcd
F=2231;C=767550
A={z%F for z in divisors(C*C)}
T={-pow(4*z,-1,F)%F for z in A}
G={x for x in range(F) if gcd(F,x)==1}
def mult(X,x):return X | {j*x%F for j in X} | {j*x*x%F for j in X}
for c in [2,4,7,9,10,13,25,29,31,41,43,48,50,66,70,81]:
 z=w+D*((c-w)*pow(D,-1,97)%97)
 u=(z+F)//(4*C)%F
 X={x for x in G if all(x**i*pow(u*pow(x,-1,F),j,F)%F not in T for i in range(3) for j in range(3))}
 B={x for x in X if all(pow(x,i,F) in X for i in range(1,1057))}
 E=sorted(X-B)

 assert 47 not in X
 assert all(pow(b,6,F)==1 for b in B)
 # Reserve one occurrence x. The remainder has divisor support in A_x.
 degrees=[]
 for x in E:
  S=mult({1},x)
  degrees.append(sum(not mult(mult(S,y),u*pow(x*y,-1,F)%F)&T for y in X))
 print(c,u,len(X),sorted(B),max(degrees),flush=True)

from shared13 import cert
from monotone_seed import step, info, check
from sympy import factorint

def simultaneous():
    initial=769757931648702917502113807261700730835569
    period=1153096223208053962587652086265591814304000
    z=initial+period*((4-initial)*pow(period,-1,97)%97)
    P=period*97
    assert z%D==w and z%97==4 and P%(97*D)==0
    print('extension',z,P)
    forms=[(P,z)]
    for q in list(range(3,48,4))+[215,55,71,F]:
        for a,b in ((1,q),(q,1)):
            if q in (55,71) and a!=1:continue
            h=gcd((a*z+b)//4,a*P//4)
            const,slope=(a*z+b)//(4*h),a*P//(4*h)
            assert gcd(const,slope)==1 and slope%q==0
            if (a,b)==(1,F):assert h==C
            if (a,b)==(1,215):assert h==1722
            assert all((4*t*pow(const,i,q)+1)%q for t in divisors(h*h) for i in range(3))
            forms.append((slope,const))
    assert len(forms)==31
    assert all(a*y!=b*x for i,(a,b) in enumerate(forms) for x,y in forms[:i])
    bad=factorint(P)
    assert all(n in bad or any(n%j==0 for j in range(2,n)) for n in range(2,32))
    assert all(c%ell for ell in bad for a,c in forms)
    print('admissible forms',len(forms))
    p=z+3335*P
    U=(p+215)//6888
    V=(p+F)//(4*C)
    assert 41*U+12==18275*V
    for val in [p,U,V]:cert(val)
    for d,k,r in [(215,1722,U),(F,C,V)]:
        assert r>d*(d*d+1)*k*k and k*r==(p+d)//4
        assert all((4*h*pow(r,i,d)+1)%d for h in divisors(k*k) for i in range(3))
        offsets=[t for t in divisors(k*k) if (k*r+t)**2%d==0]
        assert offsets==([2009] if d==215 else [])
        assert all((k*k//t*r+2*k)%(d+4*t)!=0 for t in offsets)
    assert p%701==650 and step(p,(2855,2859),701,1)==(51,55)
    den=check(p,51,55)
    assert all(x%U and x%V for x in den)
    print('certified p,U,V',p,U,V,'start error',info(p,2855,2859)[3],'denominators',den)

simultaneous()

p0=58071629220621538941169
assert p0%D==w and p0%97==4
cert(p0)
cert(p0*p0+172)
assert info(p0,3,303)[2:4]==(227,0)
check(p0,3,303)
print('Y=43 obstruction',p0,p0*p0+172,'other hit',3,303)
from shared13 import ff
for Q in (103,275):
    m=(p0*Q+1)//172
    assert 172*m==p0*Q+1 and all((t+m//t)%Q for t in divisors(m))
    print('first quotients',Q,m,ff(m))
