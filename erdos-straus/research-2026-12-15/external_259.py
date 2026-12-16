"""Local admissibility and exact residue obstructions, no primality conjecture assumed in the checks."""
from math import gcd, prod
from itertools import product
from closure_check import cert

def support(d, factors):
    A={1}
    for x in factors:
        A={z*pow(x,i,d)%d for z in A for i in range(3)}
    return A

def projections():
    # In C6 track (sum, signed support, subgroup gcd, number of nonzero terms capped at two).
    states={(0,frozenset([0]),6,0)}
    while True:
        new=states|{((t+x)%6,frozenset((y+j*x)%6 for j in (-1,0,1) for y in B),
                     gcd(g,x),min(2,k+(x!=0)))
                    for t,B,g,k in states for x in range(6)}
        if new==states:break
        states=new
    for a in range(6):
        for t,B,g,k in states:
            if t!=(-a)%6 or g!=1:continue
            assert ((5-3*a)%6 not in B)==(a in (1,5) and k==1)
    print('quotient states',len(states))

def crt(data):
    n=prod(data)
    return sum(v*(n//m)*pow(n//m,-1,m) for m,v in data.items())%n,n

def forms(A,s):
    p=4*A*s-259
    numerators=[s,p,p-1,p+111,111*p+1,259*p+1,p+703,703*p+1]
    divisors=[1,1,24,40,40,4,56,8]
    assert all(x%d==0 for x,d in zip(numerators,divisors))
    return [x//d for x,d in zip(numerators,divisors)]

def example():
    r,n=8179,49
    A=r**n
    data={16:9,9:4,25:4,49:4,11:4,13:4,17:9,19:4,23:2,29:7,31:4,37:23,419:-43}
    primes=[2,3,5,7,11,13,17,19,23,29,31,37,419]
    for l in primes+[r]:cert(l)
    assert all(pow(data[{3:9,5:25,7:49}.get(l,l)],l//2,l)==1 for l in primes[1:-2])
    assert pow(23,18,37)==36
    b,P=crt({m//gcd(m,4):((x+259)//gcd(m,4))*pow(4*A//gcd(m,4),-1,m//gcd(m,4))
             for m,x in data.items()})
    F=forms(A,b)
    C=[x-y for x,y in zip(forms(A,b+P),F)]
    assert all(x>0 for x in C)
    assert all(C[i]*F[j]!=C[j]*F[i] for i in range(8) for j in range(i))
    assert all(all(y%l and x%l==0 for x,y in zip(C,F)) for l in primes)
    assert C[0]%r and all(x%r==0 and y%r for x,y in zip(C[1:],F[1:]))
    assert P==4*9*25*49*prod(primes[4:])
    s,p,R,h,k,w,z,v=F
    assert all((p-x)%m==0 for m,x in data.items())
    assert (r%7,r%37,s%7,s%37)==(3,2,5,1)
    assert 4*419+1==43*39 and (p+43)%(4*419)==0
    print('fixed primes',primes,'additional slope prime',r)
    for d,B in [(111,[2,5,h]),(111,[2,5,k]),(259,[r]*n+[s]),(259,[w]),(703,[2,7,z]),(703,[2,v])]:
        S=support(d,B)
        print('label, stripped factor residue, size, missing target',d,B[-1]%d,len(S),-pow(4,-1,d)%d)
        assert all((4*x+1)%d for x in S)
    S=support(259,[r]*n+[s])
    assert len(S)==108 and {len({x%m for x in S}) for m in [7,37]}=={6,36}
    assert -A*s%259 not in support(259,[r]*n)
    assert len(support(259,[r]*n+[s]*3))==216

if __name__=='__main__':
    projections()
    example()

def transfer():
    d,r,C=259,8179,37
    # Strip the full r part of H, assuming v_r(N_d) >= 2 and t|N_d.
    # Here t is the least square-root multiple of the r part.
    assert r < d*(d+1)*C//4 < r*r
    for g in (1,r):
        z=4*r*r*C//g+1
        hits=[(f,z//f) for f in range(d+4*r,z+1,4*r) if z%f==0]
        print('g, 4H+1, possible labels',g,z,hits)
        assert not hits
    # Positive control with the same d, but different shared factor and C.
    # The identity alone is checked here, without a primality assumption.
    t,a=263,1
    f=d+4*t*a
    b=-pow(4*t,-1,d)%d
    Q=(1+4*t*b)//d
    while (b+a*Q)%t:
        b+=d
        Q+=4*t
    C=(b+a*Q)//t
    assert f*Q==4*t*t*C+1 and t*(d*C-4*a*b)==d*b+a
    print('identity control',t,a,b,C,f,Q)

if __name__=='__main__':
    transfer()
