"""Finite cases of the fixed-D polynomial classification for r prime, 13 mod 28."""
from sympy import divisors, factorint, primerange
from fixed_d_axes import verify

def linear_cases():
    # q=3r in the first family
    allowed=set()
    for n in divisors(8):
        for A in divisors(n):
            allowed.update(l for l in factorint(28*A*n-1) if l%28==13 and (1+3*l)%(4*n)==0)
    assert not allowed
    # d=3r. The sharp transfer bound gives r <= 93.
    solutions=[]
    for r in primerange(13,94):
        if r%28!=13:continue
        W=(3*r+1)//4
        for A in divisors(W):
            for C in divisors(W//A):
                if (7*A-C)%r or (A+C)%3:continue
                solutions.append((r,A,C,W//(A*C)))
    assert solutions==[(13,2,1,5)]
    print('fixed F1 d',solutions)
    # q>7 in the second family, with D=j r.
    candidates=[]
    for A in divisors(24):
        for j in divisors(24//A):
            for d in range(4*A*j-1,A*A*j,4*A*j):
                candidates.append((A,j,d))
                assert all(l%28!=13 or (4*A*A*j*l+1)%d!=0 for l in factorint(7*d-1))
    assert (6,1,23) in candidates
    print('fixed F2 A, q>7 excluded',candidates)
    base=[(A,j) for A in divisors(2) for j in divisors(2//A) if (4*A*A*j-1)%7==0]
    assert base==[(1,2)]
    print('fixed F2 A, q=7',base)

def verify_class(r):
    start=next(p for p in range(1,96*r,96) if (7*p+1)%r==0)
    for i in (0,1,2,10000):
        p=start+96*r*i
        s=(7*p+1)//(8*r)
        assert s%28==13
        verify(p,2,(7,1,s,(s+1)//7,2*r))
        if r==13:
            B=(p+2)//39
            verify(p,1,(B+2,2,B,1,5))
    print('progression',r,start,96*r)

if __name__=='__main__':
    linear_cases()
    for r in (13,41,181,4493):verify_class(r)
