"""Local replay of the exact one-step-short criterion and the circular distance test."""
from shared13 import cert
from sympy import divisors, n_order
from least43gap import check

def test(p,f):
    cert(p);cert(f)
    assert p%24==1 and 7<=f<p and f%8==7
    v=int(n_order(2,f))
    K=v//2
    logs={pow(2,j,f):j for j in range(-K,K+1)}
    N=(p+f)//4
    A=(N&-N).bit_length()-1
    W=N>>A
    assert A<K and 2*(K-A)-1<=K and -p%f in logs
    lam=abs(logs[-p%f])
    P={d%f for d in divisors(W)}
    delta=max(abs(logs[r]) for x in P for y in P if (r:=x*pow(y,-1,f)%f) in logs)
    hits=[(4*h+1)//f for h in divisors(N*N) if (4*h+1)%f==0]
    assert bool(hits)==(lam<=A+delta)
    if hits:check(p,f,hits[0])
    else:
        assert len(P)<=((f-1)//v)*(lam-A)
        if A==K-1:
            assert (p*p-2)*(2*p*p-1)%f==0 and delta==0
    print(p,f,'v A |lambda| delta',v,A,lam,delta,'P',sorted(P),'Q',hits)
    return bool(hits)
assert not test(457,31)
assert not test(4057,31)
assert test(2521,23)

p,f=2617,71
cert(p);cert(f)
v=int(n_order(2,f))
logs={pow(2,j,f):j for j in range(-v//2+1,v//2+1)}
N=(p+f)//4
M=(p*f+1)//4
assert (N,M)==(672,46452)
W=N//32
A=5
lam=abs(logs[-p%f])
assert (v,W,lam)==(35,21,6)
P={d%f for d in divisors(W)}
fibers=[{x for x in P if pow(x,v,f)==z} for z in [1,f-1]]
bound=max(min(c*(lam-A),v-c*(lam+A)) for c in range(1,v+1))
assert bound==2 and fibers==[{1,3},{7,21}]
assert all((4*h+1)%f for n in [N,M] for h in divisors(n*n))
assert (p+1)%7==0
print('sharp simultaneous miss',p,f,bound,fibers,'other row',check(p,7,375))
from shared13 import ff
from math import gcd
p=39153721
cert(p)
assert ff(p+1)==[2,19576861] and 19576861%4==1
N,M=(p+71)//4,(p*71+1)//4
assert ff(N)==[2]*5+[3,101963] and 101963%71==7
assert ff(M)==[2,2,3,11,37,142297] and gcd(N,M)==12
assert [r for r in ff(M) if pow(r,35,71)==70]==[11,142297]
assert all((4*h+1)%71 for n in [N,M] for h in divisors(n*n))
print('no shared negative',p,N,M,check(p,7,227))
