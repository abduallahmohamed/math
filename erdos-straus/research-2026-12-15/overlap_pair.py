"""Local verification of the two endpoint rows and the large-factor cutoff.
Run with assertions enabled from the archive directory.
"""
from math import gcd
from sympy import divisors, isprime
from monotone_seed import cert, check, info, targets


def endpoint_rows(p):
    cert(p)
    for f,Q in targets(p):
        check(p,f,Q)
        n,_,h,_,_=info(p,f,Q)
        for side,s in [('H',h),('Y',n*n//h)]:
            if n%s:continue
            t=n//s
            assert pow(s,p//2,p)==p-1
            assert (4*s+(1 if side=='H' else p*p))%f==0
            assert (side=='H' and (t+p)%f==0) or (side=='Y' and (t*p+1)%f==0)
            assert gcd(4*s+1,p*p-1)==gcd(p*p+4*s,p*p-1)
            yield side,f,Q,s


def exceptional(d,u,eps,start):
    if d==1:
        limit=(d+1)*(u*d*d+d+1)//(start-d*(d+1))
    else:
        assert start>=47 and d in divisors(24) and u<=24
        limit=1200-d*u
    ymax=d*u+2*d*(u+1)//(start-1)
    for j in range(1,max(limit,ymax)+1):
        m=d*u+j
        for k in divisors(m):
            if gcd(k,4*d*d)!=1:continue
            t=m//k
            if t+eps*d==0:continue
            candidates=set(divisors(k*abs(t+eps*d))) if j<=limit else set()
            if eps*j+u*t and j<=ymax:
                candidates.update(divisors(abs((t+eps*d)*(eps*j+u*t))))
            for f in candidates:
                if f%4!=3:continue
                D,r=divmod(d*f+t+eps*d,j)
                if r or D<start or (k*D-1)%(4*d*d) or not isprime(D):continue
                p=u*D+eps
                if p%24!=1 or not isprime(p):continue
                s=(k*D-1)//(4*d*d)
                for side,Z in [('H',k*D),('Y',p*p+k*D-1)]:
                    if Z%f:continue
                    if side=='Y' and (f>=p or (p*t+d)//f==d and eps==-1):continue
                    h=s*(d if side=='H' else t)**2
                    assert (4*h+1)%f==0
                    check(p,f,(4*h+1)//f)
                    yield D,p,f,t,k,s,side


def labels(p,F):
    N,M=(p+F)//4,(p*F+1)//4
    possible=set()
    for x in divisors(N):
        if (x+p)%F==0:possible.add(('H',N//x))
        if (p*x+1)%F==0:possible.add(('Y',N//x))
    for x in divisors(M):
        if (x+1)%F==0:possible.add(('Q',M//x))
    return possible

for p in [73,97,193,241,1201,3049,20521,2521,2161]:
    rows=list(endpoint_rows(p))
    n3=sum((4*s+1)%3==0 for _,_,_,s in rows)
    print('p, rows, via 3, via 5, via p²−1',p,len(rows),n3,
          sum((4*s+1)%5==0 for _,_,_,s in rows),
          sum(gcd(4*s+1,p*p-1)>1 for _,_,_,s in rows))
    assert bool(n3)==(p!=2161)
    for F in {f for side,f,Q,s in rows}|{Q for side,f,Q,s in rows if side=='H'}|{3,15}:
        expected={(side,s) for side,f,Q,s in rows if f==F}
        expected.update(('Q',s) for side,f,Q,s in rows if side=='H' and Q==F)
        assert labels(p,F)==expected
    if p==73:assert ('Y',7,23,10) in rows and gcd(41,p*p-1)==1
    if p==2161:
        assert ('H',23,95,546) in rows
        assert all((4*s+1)%3 for _,_,_,s in rows)
        print('2161 distinct s',sorted({s for _,_,_,s in rows}))
    if p==3049:
        assert not any(side=='H' and gcd(4*s+1,p*p-1)>1 for side,f,Q,s in rows)
        assert ('Y',231,71,164) in rows
for d in divisors(24):
    for u,eps in [(24,1),(10,-1)]:
        assert not list(exceptional(d,u,eps,47))
print('no nontrivial large-prime overlap above 43 for either sign and d dividing 24')
small=sorted(exceptional(1,24,1,3))
assert [(D,p,f) for D,p,f,*_ in small]==[(3,73,7),(3,73,15),(17,409,11),(17,409,179)]
print('all d=1 positive-sign exceptions',small)
p=28730531314489
f=367
assert (p+1)%f==0
Q=1+(p+1)//f
N,_,H,_,_=info(p,f,Q)
assert N==H
check(p,f,Q)
print('cost zero at prior control',p,f,Q)

assert not list(exceptional(1,10,-1,3))
p=1033
cert(p)
d,f,t,k=12,167,5,67
s,rem=divmod(k*43-1,4*d*d)
assert rem==0 and p+f==4*s*d*t
Q=(4*s*t*t+1)//f
check(p,f,Q)
print('sharp cutoff witness D,p,d,f,Q,s,t',43,p,d,f,Q,s,t)

from sympy import Poly, symbols
from promotion import lucas
x=symbols('x')
t=24*x+5
u=5*t-1
f=(t+1)*(u*t+1)/2
D=f+t+1
P=Poly((u*D+1).expand(),x,domain='ZZ')
assert P.primitive()[0]==1
assert P.set_modulus(7).degree()==4 and P.set_modulus(7).is_irreducible
assert all(any(P.eval(i)%ell for i in range(ell)) for ell in (2,3))
Q=5*t*t+2
assert ((5*D-1)*t*t+1-f*Q).expand()==0
p=int(P.eval(11))
lucas(p)
F,q,h=int(f.subs(x,11)),int(Q.subs(x,11)),int(D.subs(x,11))
check(p,F,q)
assert gcd((p+F)//269+1,p-1)==h and h*h>p
print('quartic example p,f,Q,overlap',p,F,q,h)
