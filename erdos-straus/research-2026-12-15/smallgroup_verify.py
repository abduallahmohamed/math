"""Exact controls for the small-subgroup conversion and failed stronger conditions."""
from math import gcd,lcm,prod
from sympy import n_order,divisors,primerange
from shared13 import cert,ff
from least43gap import check,info,step,analyze

def row(p,f):
    cert(p);cert(f)
    assert p%24==1 and f<p and f%4==3
    N=(p+f)//4
    primes=ff(N)
    order=lcm(*(int(n_order(r,f)) for r in primes))
    assert order%2==0
    P={d%f for d in divisors(N)}
    target=-pow(4,-1,f)%f
    J=P&{target*pow(a,-1,f)%f for a in P}
    hits=[]
    for H in divisors(N*N):
        if (4*H+1)%f:continue
        Q=(4*H+1)//f
        S=gcd(H,N*N//H)
        check(p,f,Q)
        data=analyze(p,f,Q)
        assert data[0]==S and (data[4]<2)==(8*S>f)
        hits.append((H,Q,S,data[4]))
    print(p,f,N,primes,order,len(P),sorted(J),hits)
    return order,len(primes),len(P),hits

m,k,c,hits=row(5857,31)
assert (m,k,c)==(10,7,10) and all(j<2 for h,q,s,j in hits)
assert info(5857,123,187)[3] and step(5857,(123,187),23,1)==(31,95)
check(5857,31,95)
m,k,c,hits=row(3143761,79)
assert (m,k,c)==(78,7,40) and hits==[(28140175,1424819,7,2)]
check(3143761,7,359)
p=2521
cert(p)
for q in [3,7]:
    for n in [(p+q)//4,(p*q+1)//4]:
        assert not any((4*h+1)%q==0 for h in divisors(n*n))
sat=[]
for f in primerange(7,p):
    if f%8!=7:continue
    N=(p+f)//4
    a=(N&-N).bit_length()-1
    v=int(n_order(2,f))
    if v<=2*a+1:sat.append((f,a,v))
assert sat==[(7,3,3)]
assert n_order(2,23)==11
print(p,'saturated rows',sat,'alternative',check(p,23,83))
p=297049
cert(p);cert(12377)
assert p==24*12377+1
labels=[]
for c in divisors((p-1)//4):
    f=4*c-1
    labels.append(f)
    for n in [(p+f)//4,(p*f+1)//4]:
        assert not any((4*h+1)%f==0 for h in divisors(n*n))
assert len(labels)==8
print(p,'restricted misses',labels,'alternative',check(p,15,19))
