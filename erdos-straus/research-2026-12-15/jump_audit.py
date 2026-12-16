"""Audit jump51.log using only the Python standard library and integer arithmetic."""
from math import isqrt, gcd, prod
from itertools import product

p=int(open('jump51.log').readline().split()[1])
primes=[a for a in range(2,762) if all(a%b for b in range(2,isqrt(a)+1))]
assert primes[-2:]==[757,761] and p%24==1
def remove(n,limit):
    factors=[]
    for t in primes:
        if t>limit:break
        while n%t==0:
            factors.append(t)
            n//=t
    return factors,n

F=remove(p-1,757)[0]
assert prod(F)**2>p and pow(73,p-1,p)==1
assert all(gcd(p,pow(73,(p-1)//r,p)-1)==1 for r in set(F))
def exact(f,a,b,q):
    if f==1:
        C=(a+b)//q
        D=(p+q)//(4*a*b)
        x,y,z=a*b*D,p*a*C*D,p*b*C*D
    else:
        C=(a+b)//q
        D=(q*p+1)//(4*a*b)
        x,y,z=p*a*b*D,a*C*D,b*C*D
    assert min(x,y,z)>0 and 4*x*y*z==p*(x*y+y*z+z*x)

def results(limit):
    hits=[]
    for q in range(3,52,4):
        for branch,n in [(1,(p+q)//4),(2,(p*q+1)//4)]:
            A,C=remove(n,limit)
            for places in product(range(3),repeat=len(A)+1):
                blocks=A+[C]
                x=prod(a for a,t in zip(blocks,places) if t==0)
                y=prod(a for a,t in zip(blocks,places) if t==1)
                if (x+y)%q==0 or (branch==1 and (x+p*y)%q==0):
                    hits.append((q,branch));break
    return hits
hits=results(757)
assert hits==[(51,2)] and (3,1) in results(761)
_,r=remove((51*p+1)//4,757)
assert 4*23**2*73**2*151*r==51*p+1
exact(2,1679,151*r,51)
exact(1,1,761,3)
# Independent cost check with prime occurrences and the residual kept whole.
A=[23,23,73,73,151,r]
best=3
for labels in product(range(3),repeat=len(A)):
    blocks=[{a for a,t in zip(A,labels) if t==j} for j in range(3)]
    x,y=[prod(a for a,t in zip(A,labels) if t==j) for j in (0,1)]
    if (x+y)%51==0:
        best=min(best,*map(len,blocks))
assert best==2
print('order certificate verified, exact q=51 and q=3 identities, minimum distinct bases',best)
print('all 757-cutoff branch hits through 51',hits)
