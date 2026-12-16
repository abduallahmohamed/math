"""Finite local certificate at least nonsquare 37. No prime-tuples assumption
is tested here. Run with assertions enabled from this directory.
"""
from math import gcd, isqrt
from sympy import divisors, isprime
from monotone_seed import info, check, step

def part(n, q):
    z = 1
    while n % q == 0:
        z *= q
        n //= q
    return z

def special(n):
    return part(n, 2)*part(n, 37)

def local(m):
    # p = 57 at 2,37 and 4 at all other primes
    s = special(m)
    t = m//s
    x = 57 + s*((-53*pow(s, -1, t)) % t)
    assert (x-57)%s == (x-4)%t == 0
    return x

def possibilities(a, b):
    assert gcd(a,b)==1
    X,Y = 57*a+b, 4*a+b
    G = special(X)*(Y//special(Y))
    m = 4*a*b
    p = local(m*G)
    assert (a*p+b)%G == 0
    z = (a*p+b)//G
    return [(e,i) for e in divisors(G) for i in (0,1) if (p+e*z**i)%m==0]

def base(k):
    return {(a,d//a) for d in divisors(k) for a in divisors(d) if gcd(a,d//a)==1}

def limit(A,B,left):
    if left:
        U,V = 16*57*A*A, 4*61*A*B
        constants = [(4,B*B),(B,4*B)]
    else:
        U,V = B*B, 61*A*B
        constants = [(4,57*A*A),(A,228*A)]
    for d,e in constants:
        assert d*e == (4*B*B if left else 4*57*A*A)
    return max(max(d,e)*(U+2)+V for d,e in constants)

def verify():
    assert pow(57,18,37)==36 and local(80640)%80640 ==24889
    print('p residue mod 80640',local(80640)%80640)
    small = base(24)|base(48)|base(72)|base(24*37)
    for a,b in small:
        assert not possibilities(a,b), (a,b)
    print('distinct base and exceptional pairs',len(small))
    rows = [(A,B,left,limit(A,B,left)) for A,B in sorted(base(24)) for left in (True,False)]
    top = max(m for _,_,_,m in rows)
    primes = bytearray([1])*(top+1)
    primes[0:2]=bytes(2)
    for t in range(2,isqrt(top)+1):
        if primes[t]:
            primes[t*t::t]=bytes((top-t*t)//t+1)
    n=0
    for A,B,left,m in rows:
        residue = (-B*pow(57*A,-1,37) if left else -57*A*pow(B,-1,37))%37
        assert residue
        for r in range(residue,m+1,37):
            if r<5 or not primes[r]:continue
            a,b = (A*r,B) if left else (A,B*r)
            assert r!=37 and (57*a+b)%37==0
            assert not possibilities(a,b), (a,b,r)
            n+=1
    print('oriented families, largest bound, ordinary prime cases',len(rows),top,n)
    assert top==2107112 and n==14089
    # An explicit outside ratio must survive the same congruence test.
    assert (4847,0) in possibilities(98,1)
    f=4847
    assert f==37*131 and isprime(131)
    p=local(392*f)
    Q=98+(98*p+1)//f
    N,_,H,e,_=info(p,f,Q)
    assert H==98*N and not e and gcd(98,p-1)==2
    assert step(p,(f+8,Q+8),2,1)==(f,Q)
    check(p,f,Q)
    print('control f, ratio, cost',f,98,2)

if __name__=='__main__':
    verify()

def companion():
    from promotion import lucas
    from sympy import totient, factorint
    # Beyond 144 use phi(4n) >= sqrt(2n).
    expensive = [n for n in range(1,145) if sum(factorint(n//gcd(n,24)).values())>=2]
    assert min((totient(4*n),n) for n in expensive)==(36,27)
    p=28730531314489
    R=(p-1)//24
    z=193631254303
    for t in (p,R,1423,1867,72883):
        lucas(t)
    assert p==24*R+1 and p%80640==24889 and p%392==249
    assert next(d for d in range(2,38) if pow(d,p//2,p)==p-1)==37
    assert z==1423*1867*72883 and 98*p+1==14541*z
    f=4847
    Q=98+3*z
    assert info(p,f,Q)[2]==98*((p+f)//4)
    assert step(p,(f+8,Q+8),2,1)==(f,Q)
    x,y,w=check(p,f,Q)
    assert check(p,4*y-p,Q)==(y,x,w)
    assert gcd(98*p+1,p-1)==3
    assert -(98*p+1)*pow(p,-1,392)%392==61 and 61*pow(3,-1,392)%392==151
    assert z%392==151
    assert all(r%392 not in (61,151) for r in factorint(98*p+1))
    hits=[k for k in divisors(98*p+1) if (p+(98*p+1)//k)%392==0]
    assert 3*z in hits and all(sum(factorint(k//gcd(k,p-1)).values())>1 for k in hits)
    print('companion p, prime R, f, Q, all k at ratio 98',p,R,f,Q,hits)
    print('prime residues of z', [r%392 for r in factorint(z)])
    assert 5*187%392==151 and gcd(5,392)==gcd(187,392)==1

if __name__=='__main__':
    companion()
