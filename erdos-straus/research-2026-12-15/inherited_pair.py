"""Mixed factors from one or two previous ordinary M misses."""
from math import gcd
from itertools import combinations_with_replacement
from retained_prime import divs,nu,cert,check
from sympy import isprime

def M(p,q):
    return (p*q+1)//4

def miss(p,q):
    return all((4*h+1)%q for h in divs(M(p,q)**2))

def build(p,q,r):
    assert q<=r and q%4==r%4==3
    for L in range(3,q,4):
        for i in divs((q-L)//4):
            z=(q-L)//(4*i)
            if z==1:continue
            for j in divs((r-L)//4):
                w=(r-L)//(4*j)
                if w==1:continue
                f,v=divmod(4*z*w+1,L)
                if v:continue
                x,y=w+f*i,z+f*j
                if M(p,q)%x or M(p,r)%y:continue
                Q=q+4*x*j
                assert Q==r+4*y*i and 4*x*y+1==f*Q
                assert M(p,Q)%x==M(p,Q)%y==0
                assert 96*Q<=32*q*r+(q-3)*(r-3) and z*w>=8
                check(p,f,Q)
                yield (f,Q,x,y,L,i,j,z,w)

def direct(p,q,r):
    for x in divs(M(p,q)):
        if x>(17*q*r//48-q)//4:continue
        for y in divs(M(p,r)):
            if y>(17*q*r//48-r)//4:continue
            for j in range(1,(r-3)//8+1):
                Q=q+4*x*j
                if Q<=r or (Q-r)%(4*y):continue
                f,v=divmod(4*x*y+1,Q)
                if v:continue
                i=(Q-r)//(4*y)
                z,w=y-f*j,x-f*i
                yield (f,Q,x,y,q-4*i*z,i,j,z,w)

def compare(p,hi):
    cert(p)
    missed=[q for q in range(3,hi+1,4) if miss(p,q)]
    out=[]
    for q,r in combinations_with_replacement(missed,2):
        A=set(build(p,q,r))
        assert A==set(direct(p,q,r))
        for row in sorted(A):
            if q==r:
                assert q>=8*nu(p)+3
            out.append((q,r,row))
    print(p,nu(p),missed,'count',len(out),'first',out[:1])
    return out

if __name__=='__main__':
    for p in (241,2521,3049,555361,1672609,10993):
        out=compare(p,43)
        if p==10993:assert (43,43,(27,623,145,29,3,5,1,2,10)) in out
    for p,q,r in [(769,11,19),(54121,35,47)]:
        cert(p)
        assert miss(p,q) and miss(p,r)
        A=set(build(p,q,r))
        assert A==set(direct(p,q,r)) and A
        print('distinct controls',p,q,r,sorted(A))
    assert check(10993,27,623)
    assert not miss(54121,19)
    assert all((4*h+1)%q for q in (35,47) for h in divs(((54121+q)//4)**2))
