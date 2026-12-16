"""Check fixed local identities used for the variable-r obstruction."""
from itertools import product
from math import gcd,prod
from sympy.ntheory.modular import solve_congruence
from shared13 import L,ff,cert,reach
from d143 import ds
from fractions import Fraction

M=328648320
H={3:(1,1),7:(2,2),11:(9,39),15:(32,8),19:(65,5)}
C0=400609801
D0=67983
period=63*139*10*M
def forms(r,c):
    d=(416*r*r+1)//63
    p=208*r*c-d
    B=63*c-2*r
    nums=[p,c,B]
    for q in H:
        for (a,b),h in zip(((1,q),(q,1)),H[q]):
            w,rem=divmod(a*p+b,4*h)
            assert not rem
            nums.append(w)
            assert not reach(q,ff(h)+[w])&({q-1,-p%q} if a==1 else {q-1})
    return nums

def local():
    assert gcd(277,period)==1
    p0=208*277*C0-506655
    assert p0%L==112561 and p0%19==17 and p0%169==85
    assert (p0+D0)%(256*13)==0
    primes=set(ff(M))
    assert primes=={2,3,5,7,11,13,19}
    for q in H:
        for h in H[q]:
            assert (130*M)%(4*h*prod(primes))==0 and (130*M)%(4*h*q)==0
    assert gcd(prod(forms(277,C0)),130*M)==1
    r=277+20*period;cert(r)
    d=(416*r*r+1)//63
    assert d%139==0 and r%139==138
    assert (d-506655)%(130*M)==0
    for J in (6,13,99,150):
        two=2**(J-2)
        w=((d-D0)//208*pow(r,-1,two))%two
        assert (d-D0)%208==0
        c,step=map(int,solve_congruence((C0,10*M//16),(3,139),(w,two)))
        nums=forms(r,c)
        slopes=[x-y for x,y in zip(forms(r,c+step),nums)]
        p=nums[0]
        assert (p+D0)%(52*2**J)==0 and p%169==85
        assert p%139==71 and nums[2]%139==52
        assert all(gcd(s,b)==1 for s,b in zip(slopes,nums))
        assert all(s*y!=b*x for i,(s,b) in enumerate(zip(slopes,nums)) for x,y in zip(slopes[:i],nums[:i]))
        assert all(prod(nums)%ell for ell in primes|{139,r})
    print('progression step, seed p, control prime r',period,p0,r)
    print('13 primitive nonproportional forms and signed residuals checked')

def random_binary():
    # Bound tau(v)^4/v. Each local term decreases beyond exponent 15.
    ratio=prod(max(Fraction((e+1)**4,l**e) for e in range(16))
               for l in (2,3,5,7,11,13))
    assert ratio<9**4 and 17**4<2*16**4 and 9**4*53<26**4
    factors=[ds(ff(52*2**k+1)) for k in range(95)]
    for j in range(48):
        blocked={d%(52*2**j) for i in range(j+1) for d in factors[i+j]
                 if (d-D0)%(52*2**min(6,j))==0}
        assert blocked==({4751} if j>=34 else set()), (j,blocked)
    tail=Fraction(1664*(49*4+12),2**24)
    assert tail+Fraction(1,2**28)<Fraction(21,1000)
    print('binary exclusions through 47: one nested class from 34, total bound',tail+Fraction(1,2**28))

def connected():
    def tests(m,r,c):
        return [(i,j,k) for i,j,k in product(range(5),range(3),range(3))
                if (52*2**i*r**j*c**k+1)%m==0]
    assert tests(139,-1,3)==[(3,0,0),(3,2,0)]
    assert tests(63,277,-2*277)==[(1,0,2),(3,2,0)]
    # At label d' multiply by 63^k and evaluate in X^2=-1/104.
    # Check the norm separation for all k>0 at the smallest r, hence larger r too.
    for i,j,k in product(range(3),repeat=3):
        if k==0:
            assert (4**i*104**2==4*104**j)==((i,j)==(1,2))
        else:
            assert 4**i * (416*277**2+1)**k *104**2 > 4*104**(j+k)*63**(2*k)
    print('two component edges verified by residues and norm separation')

def reconstruction():
    # Two arithmetic controls for the counting injection, one on either branch.
    for r,a,k,n,A in [(277,11,2,19667,71),(1033,11,340,151851,21693)]:
        cert(r)
        d=(1+52*r*a)//63;Q=63+52*r*k
        y=n//r
        assert n%r==0 and y<r and n%A==0 and d*Q-1==52*n*A
        if A%r:
            assert y%A==0 and 63*y*A-63*a-k==52*a*k*r
        else:
            x=A//r
            ell=(63*a+k)//r
            assert y%x==0 and 63*y*x==ell+52*a*k and ell*r==63*a+k
        c=((8*r-a)//63)*pow(4,-1,y)%y
        assert (4*c+(a-8*r)//63)%y==0
    print('both candidate counts inverted')

if __name__=='__main__':
    local()
    random_binary()
    connected()
    reconstruction()
