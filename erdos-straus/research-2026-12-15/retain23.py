"""Pointwise classification when 23p+1=312R with R prime.
The generic loop tests only the t>0 unsplit case at Q>q.
Run from erdos-straus/research-2026-12-15 with nice -n 10 python3 retain23.py.
"""
from math import gcd
from split289 import divisors
from shared13 import cert
from monotone_seed import check, info, step


def unsplit(q, g, verbose=False):
    assert gcd(q, g) == 1 and q % 4 == 3 and q >= 3
    w0 = (-g) % q
    counts = [0]*7
    candidates = []
    for z in range(-(g*g//3), (g*g-1)//w0+1):
        if (z+g) % q or z == -g:
            continue
        counts[0] += 1
        square = ((z+g)//q)**2
        for t in divisors(square):
            counts[1] += 1
            D = square//t
            for a in divisors(4*g*g+t):
                if a%4 != 3:
                    continue
                counts[2] += 1
                m = (4*g*g+t)//a
                k, rem = divmod(q*t-m, 4*z)
                if rem:
                    continue
                counts[3] += 1
                if k <= 0:
                    continue
                counts[4] += 1
                w = 4*k*q*D-2*g-z
                if w <= 0 or (w+g)%q:
                    continue
                counts[5] += 1
                assert q*D*m == g*g-w*z
                R, rem = divmod(q*w+k, m)
                if verbose:
                    common = gcd(q*w+k,m)
                    print('z t D a m k w',z,t,D,a,m,k,w,'R',(q*w+k)//common,'/',m//common)
                if rem:
                    continue
                counts[6] += 1
                candidates.append((R,k,a,z))
    if verbose:
        print('z, t, a, integer k, positive k, w, integer R',counts)
    return candidates


def run():
    q,g = 23,78
    assert pow(4*g,-1,q)==16
    assert all(pow(b,11,q)==1 for b in (2,3,13,16))
    assert pow(-1,11,q)==22
    # At Q=q, all divisors of M² are squares modulo q.
    # At Q>q, shared R gives Q<=q*(2*g//q)**2.
    limit = q*(2*g//q)**2
    small = []
    for R in range(16, (limit-q)//4+1, q):
        if any(1 < b < R for b in divisors(R)):
            continue
        cert(R)
        p = (4*g*R-1)//q
        for Q in range(q+4*R,limit+1,4*R):
            M = (p*Q+1)//4
            assert M%R==0
            assert all((4*h+1)%Q for h in divisors(M*M))
            small.append((R,p,Q))
    print('small shared check',small)
    assert small==[(131,1777,547)]
    assert not unsplit(q,g,True)
    # Both signs of z occur for other data. Check real endpoints.
    for b,c,R,k,a,z in [(3,7,61,1,199,2),(3,16,13,2,27,-4)]:
        assert (R,k,a,z) in unsplit(b,c)
        p,Q = (4*c*R-1)//b,b+4*R*k
        cert(p)
        cert(R)
        check(p,a,Q)
        _,M,Hp,_,_ = info(p,a,Q)
        assert M%R==0 and (M*M//Hp)%(R*R)==0
    possible = {a:(-a)%q for a in divisors(g) if a%4==3}
    assert possible=={3:20,39:7} and 14 not in possible.values()
    for p,a in [(42961,3),(652609,39)]:
        R = (q*p+1)//(4*g)
        cert(p)
        cert(R)
        assert 4*g*R==q*p+1 and p%q==possible[a]
        Q = q+4*R*(g//a)
        n,M,H,_,_ = info(p,a,Q)
        assert M%R==0 and H==q*n and n%q==0
        start = a+4*q,Q+4*q
        assert info(p,*start)[3] and step(p,start,q,1)==(a,Q)
        print('exception',p,'R',R,'start',start,'exit',(a,Q),'denominators',check(p,a,Q))


if __name__=='__main__':
    run()
