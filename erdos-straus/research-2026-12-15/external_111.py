"""Pointwise certificate and sharp controls at first label f=111.

An angle u represents the power 2^u. The second coordinate represents a
factor (-1)^s. Work on Z/36 x Z/2, then check the controls separately on
ordinary divisors in Z/111.
"""
from math import gcd,prod
from itertools import product
from closure_check import cert, divs, ff
from monotone_seed import check, step, info

classes=[2,5,13,15,17,19,20,23,24,29]
mask=(1<<36)-1
angles={(-1)**s*pow(2,u,111)%111:(u,s) for u,s in product(range(36),range(2))}
assert len(angles)==72 and angles[5]==(23,0)

def rotate(x,n):
    n%=36
    return ((x<<n)|(x>>(36-n)))&mask

def add(state,t):
    even,odd=state
    u,s=t
    x,y=(odd,even) if s else (even,odd)
    return (even|rotate(x,u)|rotate(x,-u),odd|rotate(y,u)|rotate(y,-u))

def longest(c,b):
    # c=None means Q=111 with at least one prime of sign 1.
    dual=c is None
    d=0 if dual else next(i for i in range(36) if -pow(2,-i,37)%37==c)
    V=(33-23*b-d)%36
    A=sum(1<<x for x in {(i+23*j)%36 for i in (-1,0,1) for j in range(-b,b+1)})
    if not dual and (A>>d)&1:return -1
    choices=[(i,s) for i in range(1,18) if gcd(36,i)==1 for s in [0,1]]
    best=-1
    def visit(state,k,totals,parity,count,negative):
        nonlocal best
        # Replacing the rest by one occurrence cannot create a hit.
        if dual and not negative:
            # Reserve one negative occurrence, merge everything beyond that.
            feasible=[(v,(V-u-v)%36) for v in range(36) for u in totals
                      if not add(add(state,(v,1)),((V-u-v)%36,1))[1]&1]
            exact=any(gcd(v,36)>1 and gcd(w,36)>1 for v,w in feasible)
        else:
            tails=[((V-u)%36,parity^int(not dual)) for u in totals]
            feasible=[t for t in tails if not (add(state,t)[dual]>>d)&1]
            exact=any(gcd(t[0],36)>1 for t in feasible)
        if not feasible:return
        if exact:best=max(best,count)
        assert count<(7 if dual else 10)
        for i in range(k,len(choices)):
            u,s=choices[i]
            new=add(state,(u,s))
            if (new[dual]>>d)&1:continue
            visit(new,i,{(x+y)%36 for x in totals for y in (u,-u)},parity^s,count+1,negative or s)
    visit((A,0),0,{0},0,0,False)
    return best

def example(primes,expected):
    n=prod(primes)
    p=4*n-111
    assert p%24==1 and p%37==17 and p%5==4
    for t in [p,(p-1)//24]+primes:cert(t)
    assert next(i for i in range(2,38) if pow(i,p//2,p)==p-1)==37
    assert sum(gcd(angles[r%111][0],36)==1 for r in primes[2:])==expected
    # Direct 0,1,2 exponents per prime occurrence. Store the least divisor.
    minima={1:1}
    for r in primes:
        new={}
        for v in minima.values():
            for h in (v,v*r,v*r*r):
                new[h%111]=min(h,new.get(h%111,h))
        minima=new
    h=minima.get(-pow(4,-1,111)%111)
    print('count, prime, reached residues, least H',expected,p,len(minima),h)
    assert (h is None)==(expected==9)
    if expected==9:
        M=(111*p+1)//4
        assert all(t%111!=83 for t in divs(M*M))
        print('dual miss, factors',sorted(ff(M)))
    if h is not None:
        Q=(4*h+1)//111
        check(p,111,Q)
        r=next(r for r in primes if h%r==0)
        previous=(111+4*r,Q+4*r)
        assert step(p,previous,r,1)==(111,Q)
        print('predecessor, error, exit',previous,info(p,*previous)[3],(111,Q))

if __name__=='__main__':
    print('b then maximal failing count, -1 means automatic',classes)
    for b in range(1,7):
        bounds=[longest(c,b) for c in classes]
        print(b,bounds)
        assert max(bounds)==[9,4,3,2,1,-1][b-1]
    dual=[longest(None,b) for b in range(1,8)]
    assert dual==[6,5,4,3,2,-1,-1]
    print('Q=111 with a negative occurrence',dual)
    common=[2,5,1093,1759,2203,2647,3313,4201,457]
    example(common+[4423,161441743],9)
    example(common+[1123,1567,1789,455773741],10)
