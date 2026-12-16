"""Exact obstruction for every frontier list. Only simultaneous primality is conditional."""
from itertools import combinations
from math import gcd,prod
from sympy import primerange,divisors
from sympy.ntheory.modular import crt
from shared13 import cert
from least43gap import check,info,step
from m71_shape import target,forbidden,extend
large={6:71503,12:72077,52:71549,56:71411}
escape=1115579
for x,r in large.items():
    cert(r)
    assert r%71==x and r>71*139
cert(escape)
assert 4*escape+1==139*32103
def frontier():
    for m in range(2,21,2):
        k=10-m//2
        for j in range(m+1):
            for l in range(k+1):
                if j+2*l==5:
                    yield {6:k-l,12:l,52:m-j,56:j}

def progression(counts,branch,w,*,extra=None):
    L=prod(large[x]**b for x,b in counts.items())
    assert L%71==target
    base={q:1 for q in primerange(2,136)}
    base.update({2:57,3:w,17:4,71:branch})
    if extra:base.update(extra)
    spec={q**16 if q<5 else q**5:val for q,val in base.items()}
    for x,b in counts.items():
        if b:
            modulus=large[x]**(b+1)
            spec[modulus]=(48*L-1)*pow(71,-1,modulus)%modulus
    spec[escape**2]=-139
    a,P=map(int,crt(list(spec),list(spec.values())))
    assert a>139 and a%256==57 and a%27==w and a%71==branch
    forms=[]
    def form(b,c,den):
        u,v=divmod(a*b+c,den)
        assert v==0 and P*b%den==0 and u>0
        v=P*b//den
        assert gcd(u,P)==1 and gcd(u,v)==1,(b,c,den,gcd(u,P))
        forms.append((u,v))
        return u,v
    form(1,0,1)
    form(1,1,2)
    V,dV=form(1,71,384)
    U,dU=form(71,1,48*L)
    assert dV%71==dU%71==0 and U%71==1 and V%71=={7:59,61:7}[branch]
    assert not any((4*h*V**i+1)%71==0 for h in divisors(96**2) for i in range(3))
    support={1}
    for r,b in counts.items():
        for _ in range(b):support=extend(support,r)
    assert not support&forbidden
    for f in range(3,136,4):
        if f==71:continue
        for b,c in [(1,f),(f,1)]:
            g=gcd((a*b+c)//4,P*b//4)
            u,v=form(b,c,4*g)
            assert v%f==0
            assert not any((4*h*pow(u,i,f)+1)%f==0 for h in divisors(g*g) for i in range(3)),(f,b,g,u%f)
    assert len(forms)==70
    assert all(u*y!=v*x for (u,v),(x,y) in combinations(forms,2))
    assert all(P%q==0 for q in primerange(2,len(forms)+1))
    # Optional extra Schinzel polynomial testing the fourth t=71 endpoint.
    B=3*5*19
    while (a*a+284)%(3*B)==0:B*=3
    assert (3**3*5*19)%B==0 and (a*a+284)%B==0 and P%B==0
    assert gcd((a*a+284)//B,P)==1 and (P//B)%B==0
    assert not any((a+d)%284==0 for d in divisors(B))
    assert all(P%q==0 for q in primerange(2,len(forms)+3))
    f,Q=139,32103
    assert a%escape==(-139)%escape and P%escape==0
    for p in [a,a+P]:
        start=(f+4*escape,Q+4*escape)
        n,_,H,e,_=info(p,*start)
        assert H%53==0 and n%53 and P%53==0 and e
        assert step(p,start,escape,1)==(f,Q)
        check(p,f,Q)
    if extra:return a,P,forms
    return len(forms)
if __name__=='__main__':
    for b in [7,61]:
        for w in ([4,7] if b==7 else [4,7,13,16,22,25]):
            ns=[progression(c,b,w) for c in frontier()]
            print('branch',b,w,'lists',len(ns),'forms',set(ns))
