"""Two orientations for F2. All counts use exact arithmetic and deterministic inputs."""
from math import gcd,prod
from fractions import Fraction as F
from collections import Counter
from unit_pair import trim, explicit, target, divisors, factorint, primerange, isprime, triple

def reduced(d):
    B=prod(int(r)**(int(e)//2) for r,e in factorint(d).items())
    return B,d//(B*B)

def delayed():
    rescued=Counter()
    for line in open('unit_pair.log'):
        if not line.startswith('delayed'): continue
        p,q,nextq=map(int,line.split()[1:])
        N,V=trim(p,q,6)
        M,_=trim(p,q,2)
        assert not target(M,q) and not target(V,q)
        good=0
        for d in divisors(N*N):
            if (4*d+1)%q: continue
            k=(4*d+1)//q
            Y,Z=trim(p,k,2)
            assert Y*Y%d==0 and (Z*Z)%d!=0
            other=Y*Y//d
            assert (4*other+1)%k==0
            u=(4*other+1)//k
            B,D=reduced(d)
            A,E=reduced(other)
            assert E==D and A*B*D==Y
            assert triple(p,6,(B,D,q))==triple(p,2,(A,B,k))==triple(p,6,(A,D,u))
            ok=Z*Z%other==0
            if ok:
                explicit(p,k,2,other)
                good+=1
            else:
                assert target(Z,k) is None
                assert all((4*x+1)%k for x in divisors(Z*Z))
            print('p q d k oppositeF6shift cap-defect-original cap-defect-opposite',p,q,d,k,u,
                  d//gcd(d,Z*Z),other//gcd(other,Z*Z))
            rescued['pairs']+=1
        rescued['primes']+=int(good>0)
        rescued['solutions']+=good
    assert rescued==Counter(pairs=10,primes=4,solutions=7)
    print('delayed cases',sorted(rescued.items()))

def certificate(p,q):
    M,V=trim(p,q,2)
    N,U=trim(p,q,6)
    g=gcd((p-1)//4,(q+1)//4)
    loss=M//V
    # At most one prime in the loss, and its valuation no larger than the cap.
    one=len(factorint(loss))<=1 and g%loss==0
    return one,one and U==N,g%loss==0

def small():
    counts=Counter()
    seen=set()
    for p in primerange(73,3001):
        if p%24!=1:continue
        for q in primerange(3,min(p,260)):
            if q%4!=3:continue
            one,both,shallow=certificate(p,q)
            M,V=trim(p,q,2)
            N,U=trim(p,q,6)
            D=divisors(M*M)
            ok=all(V*V%d==0 or V*V%(M*M//d)==0 for d in D)
            assert ok==one
            assert both==(ok and U*U%(N*N)==0)
            assert shallow==(V*V%M==0)
            ds=[d for d in D if (4*d+1)%q==0]
            kept=[d for d in ds if V*V%d==0]
            assert not one or not ds or kept
            if kept:explicit(p,q,2,kept[0])
            if ds and not kept:
                counts['miss despite original success']+=1
                if (p,q) in [(601,167),(1777,239)]:
                    print('negative control p q M V targets',p,q,M,V,ds)
                    seen.add((p,q))
            counts['prime pairs']+=1
            counts['all pairs protected']+=one
            counts['protected with actual hit and trimming']+=int(one and M!=V and bool(ds))
            counts['success outside certificate']+=int(not one and bool(kept))
    assert len(seen)==2 and min(counts.values())>0
    print('small controls',sorted(counts.items()))

def products():
    # a and b are respectively loss and shallow-loss probabilities for one side.
    R=list(primerange(3,1001))
    a=[F(1,r*(r-1)) for r in R]
    b=[F(1,r*r) for r in R]
    joint=F(3,4)*prod(1-2*x for x in a)*(1+sum(y/(1-2*x) for x,y in zip(a,b)))
    single=F(3,4)*prod(1-x for x in a)*(1+F(1,6)+sum(y/(1-x) for x,y in zip(a,b)))
    bulk=F(7,8)*prod(1-x+y for x,y in zip(a,b))
    for name,value,tail,lim in [('joint',joint,2,506),('F2',single,1,781),('centered',bulk,1,812)]:
        lower=value*(1-F(tail,1000))
        print(name,'lower bound in billionths',int(lower*10**9))
        assert lower>F(lim,1000)

def local():
    # Exhaust all unit classes, using smaller compatible prime powers for testing.
    for r in (2,3,5,7,11):
        for v in (1,2):
            s=r**v
            p=4*s+1
            m=r**(2*v+1)
            C=Counter()
            for u in range(m):
                q=4*u-1
                if q%r==0:continue
                n=(s+u)%r**(v+1)==0
                a=(p*u-s)%r**(v+1)==0
                b=(p*u-s)%m==0
                assert (a==n if r==2 else not (a and n))
                C['N']+=n
                C['M']+=a
                C['deep']+=b
                C['total']+=1
            assert C['N']==C['M']==r**v and C['deep']==1
            assert C['total']==(m if r==2 else m-m//r)
    print('local residue counts exact for 10 prime-power cases')
    for p in (101641,):
        C=Counter()
        for q in primerange(50001,100001):
            if q%4!=3:continue
            one,both,shallow=certificate(p,q)
            C['prime shifts']+=1
            C['joint']+=both
            C['F2']+=one
            C['centered']+=shallow
        print('p',p,sorted(C.items()))

if __name__=='__main__':
    products()
    local()
    small()
    delayed()
