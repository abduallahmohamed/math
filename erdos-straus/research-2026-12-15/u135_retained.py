"""Finite parts of the residual-factor obstruction and its conditional extension."""
from math import prod,gcd
from sympy import divisors, jacobi_symbol, primerange
from shared13 import ff,cert
from least43gap import info,check,step
from m71_lift import progression,frontier,large

def exits(p,q):
    factors=ff((p*q+1)//4)
    S={1:1}
    for x in factors:
        S={m*pow(x,i,q)%q:h*x**i for m,h in S.items() for i in range(3)}
    return (-pow(4,-1,q))%q in S
def strict(p,f,Q,r):
    start=(f+4*r,Q+4*r)
    assert info(p,*start)[3] and step(p,start,r,1)==(f,Q)
    check(p,f,Q)
    print('strict',start,'to',f,Q,'prime',r)
def test137():
    p0,p1=17495197890075668281,1038048773646616213561
    for p in (p0,p1):
        U=(p+135)//4544
        assert U%137==0
        labels=sorted({3,7}|{k for k in divisors(284*U//137) if k%4==3})
        successes=[k for k in labels if exits(p,k*137)]
        print('137 lift',p,'count',len(labels),'winning L',successes)
        assert successes==([] if p==p0 else [7])
    strict(p1,183683,959,3)
def checkN(p,d,u):
    # The remaining three-condition test for N_d=ur. Size separate.
    ts=[t for t in divisors(u*u) if (p+4*t)**2%d==0]
    for t in ts:
        F=d+4*t
        assert (u*(p-d))%F
    return ts
def checkM(p,d,w):
    assert all((f+p)%(4*d) for f in divisors(w))
def actual():
    p=20680340677133881
    assert (p%2453760,p%13)==(676921,3)
    cert(p);cert((p+1)//2)
    for d,u in [(135,1136),(71,96),(39,40)]:
        r=(p+d)//(4*u)
        cert(r)
        assert 4*u*r==p+d and r>d*(d*d+1)*u*u
        assert all((4*h*r**i+1)%d for h in divisors(u*u) for i in range(3))
        print('N',d,'excluded',r,'t',checkN(p,d,u))
    for d,w in [(71,492),(39,20)]:
        r=(p*d+1)//(4*w);cert(r)
        z=(-w)%d
        assert 4*w*r==p*d+1 and r>max(2*w*w,2*d*w) and r*d*z>(d*d+1)*w*w
        assert not exits(p,d)
        checkM(p,d,w)
        print('M',d,'excluded',r,'residue',r%d)
    assert pow(41,35,71)==70
    W=(39*p+1)//80
    assert W%3==2 and jacobi_symbol(W,13)==-1
    strict(p,3,31,23)
def extended():
    # Conditional case: 73 primitive linear forms. Count M_71 only via
    # its stripped residual. The old script also checks the 139 exit.
    for w in (4,7):
        num=0
        for counts in frontier():
            L=prod(large[x]**b for x,b in counts.items())
            a,P,F=progression(counts,7,w,extra={13:3,223:1,419:4,431:4,4679:4})
            assert a%13==3 and a%419==a%4679==4
            assert P%136320==0 and (a+4679)%136320==0
            F.append(((a+4679)//136320,P//136320))
            for q,n in [(223,994),(791,18744)]:
                assert (a*q+1)%(4*n)==0 and P%(4*n)==0
                z=(a*q+1)//(4*n)
                F.append((z,P*q//(4*n)))
                assert not any((4*h*z**i+1)%q==0 for h in divisors(n*n) for i in range(3))
            assert len(F)==73
            assert all(gcd(u,P)==1 and gcd(u,v)==1 and u>0 and v>0 for u,v in F)
            assert all(u*y!=v*x for i,(u,v) in enumerate(F) for x,y in F[:i])
            assert all(P%q==0 for q in primerange(2,74))
            for d,u in [(3,1),(39,40),(71,96),(135,1136),(4679,34080)]:
                r=(a+d)//(4*u)
                assert (r,P//(4*u)) in F and P%(4*u*d)==0
                assert not any((4*h*r**i+1)%d==0 for h in divisors(u*u) for i in range(3))
                for t in checkN(a,d,u):assert P%(d+4*t)==0
            for d,u in [(3,1),(39,20),(71,12*L),(135,4)]:
                assert ((a*d+1)//(4*u),P*d//(4*u)) in F
                assert P%(4*d)==0
                checkM(a,d,u)
            assert ((a+1)//2,P//2) in F
            num+=1
        print('w',w,'admissible tuples',num,'length',len(F))
if __name__=='__main__':
    test137()
    actual()
    extended()
