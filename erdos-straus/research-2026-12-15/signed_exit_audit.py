"""Exhaust signed labels by a square test on every divisor of N. Run with assertions."""
from math import isqrt, prod
from sympy import factorint, divisors
from monotone_seed import check, info, step
from signed_split import cubic, split


def scan(p):
    assert p%24 == 1 and all(p%i for i in range(2,isqrt(p)+1))
    rows=set()
    # Visit (N,V) directly, V divides N. The other algorithms factor kp±1
    # or p plus a signed summand instead.
    for v in range(1,p//2+1):
        for n in range((p//4//v+1)*v,p//2+1,v):
            f=4*n-p
            for s in (-1,1):
                t=f*f-16*s*v
                if t<0 or isqrt(t)**2!=t:continue
                x=(f+isqrt(t))//2
                y=f-x
                if y%2:x,y=y,x
                assert x%4==3 and y%4==0 and x*y==4*s*v
                rows.add((x,y//4,n//v))
    assert rows==cubic(p)
    assert {(x,j) for x,j,k in rows}==set(split(p))
    return rows


def replay(p):
    rows=scan(p)
    budget=0
    count=0
    hits=[]
    for x,j,k in sorted(rows):
        f=x+4*j
        v=abs(x*j)
        restricted=set()
        for z in divisors(v):
            for h in divisors(k*k):
                budget+=1
                if (4*z*z*h+1)%f==0:restricted.add(z*z*h)
        actual=set()
        for H in divisors((v*k)**2):
            count+=1
            Q,t=divmod(4*H+1,f)
            if t:continue
            D=prod(r for r,e in factorint(H).items() if e%2)
            if k%D==0: actual.add(H)
            hits.append((x,j,k,f,H,Q,D))
            check(p,f,Q)
        assert restricted==actual
    print('p, rows, restricted tests, full tests, hits',p,len(rows),budget,count,hits)
    return hits


def route(p,f,Q):
    r=min(factorint((f*Q-1)//4))
    seed=(f+4*r,Q+4*r)
    assert step(p,seed,r,1)==(f,Q)
    print('p, start, error, step prime, terminal, denominators',p,seed,info(p,*seed)[3],r,(f,Q),check(p,f,Q))


if __name__=='__main__':
    assert replay(2521)==[(-1,6,106,23,477,83,53)]
    assert replay(94441)==[(-1,30,788,119,63040,2119,985)]
    route(94441,119,2119)
    route(94441,27,31)
    p=908472889
    rows=cubic(p)
    assert {(a,j) for a,j,k in rows}==set(split(p))
    wins=[(a,j,k) for a,j,k in rows if any((4*H+1)%(a+4*j)==0
                                           for H in divisors((a*j*k)**2))]
    minimum=[row for row in wins if min(map(abs,row))<=29]
    print('p, rows, winning rows, coordinate at most 29',p,len(rows),len(wins),minimum)
    assert (len(rows),len(wins),minimum)==(108,8,[(-29,1955,4006)])
    route(p,7791,3883)
