"""Finite checks for the 13-adic branches. No prime-tuple conjecture is used in the checks."""
from math import gcd,isqrt
from sympy.ntheory.modular import crt
from common_prime import divs,signed,ff,cert
from monotone_seed import check

def levels(i):
    L=13**(2*i+1)
    m=13**(i+1)
    seen=set()
    roots={}
    # a<=b and 4ab-L<=a+b, so a<=sqrt(L).
    for a in range(1,isqrt(L)+1):
        for b in range(max(a,L//(4*a)+1),(L+a)//(4*a-1)+1):
            T=4*a*b-L
            v,rem=divmod(a+b,T)
            if rem or v%13==0:continue
            k=13**i*v
            h,j=4*v*a-1,4*v*b-1
            assert h*j==1+52*k*k and a*T*v<=L
            assert h*T==4*a*a+L
            seen.add((v,h,j))
            for f in (h,j):
                if -f%13 in (2,7):roots.setdefault(-f%m,(v,f))
    print('i, total pairs, compatible residue count and classes',i,len(seen),len(roots),sorted(roots))
    assert not {2,7}&roots.keys()
    return roots

def residues(b):
    base=b%13
    # Modulus for the base labels only. The proof increases it for the chosen k.
    C=2**7*3**4*5**2*7**2*11*17*19*23*31
    p,L=map(int,crt([C,13**4],[1,b]))
    print('b,p mod base period,period',b,p,L)
    for q in range(3,40,4):
        for side,U in [('N',(p+q)//4),('M',(p*q+1)//4)]:
            extra=(side,q,base) in [('N',19,7),('M',11,7),('N',11,2),('M',19,2)]
            D=(q+1)//4*(13 if extra else 1)
            R,rem=divmod(U,D)
            assert not rem and gcd(R,L)==1 and L%(16*D*q)==0
            assert (-(p if side=='N' else 1))%q not in signed(ff(D)+[R],q)
            if side=='M':
                assert all((f+p)%(4*q) for x in divs(D) for f in (x,x*R))
            if side=='N': assert all((D*R+t)**2%q for t in divs(D*D))
            if extra or (q==39 and side=='N'):
                assert R%4==1
                if side=='N':assert all((D*R+t)**2%q for t in divs(D*D))
                else:assert not any((p+f)%(4*q)==0 for f in divs(D))
                print('residual',side,q,D,R%q,R%4)
    for U in [(p+13)//14,(13*p+1)//14]:
        assert gcd(U,L)==1 and all((f+p)%52 for f in (1,7,U,7*U))
    assert all((f+p)%52 for f in (1,53))

def constructive(i,v,h):
    k=13**i*v
    assert (1+52*k*k)%h==0 and (h+1)%(4*v)==0
    # Verify actual exits on the positive classes, without assuming the tuple.
    p0,L=map(int,crt([4*v,13**(i+1),h,24],[1,-h,1,1]))
    from sympy import isprime
    p=next(p0+n*L for n in range(10000) if p0+n*L>h and isprime(p0+n*L))
    cert(p)
    assert p%24==1 and (p+h)%(52*k)==0
    N=(p+h)//4
    H=N*N//(13*k*k)
    Q=(4*H+1)//h
    direct=(1+52*k*k)//h
    print('direct p,k,f,Q',p,k,h,direct,check(p,h,direct))
    print('positive p,k,f,Q' ,p,k,h,Q,check(p,h,Q))

if __name__=='__main__':
    for b in (2,7):residues(b)
    L=[levels(i) for i in range(4)]
    assert L[1][98]==(18,71) and L[1][119]==(18,40103)
    for h in (71,40103):constructive(1,18,h)
