"""Every twelve primitive occurrences at 259 can supply a generator of {0} x 6C36.

Represent a subset in the group C6 x C36 as six consecutive 36-bit blocks.
Negate each input as needed to make u = 1 mod 6. By scaling u by the
inverse of the first u and shearing v, the first element becomes (0,1).
These automorphisms preserve the two generators of the indicated kernel.
"""
from itertools import product

full=(1<<216)-1
def mask(v,u):return 1<<(36*v+u)
forbidden=mask(0,6)|mask(0,30)
def move(A,v,u):
    k=36*v
    if k:A=((A<<k)&full)|(A>>(216-k))
    m=((1<<(36-u))-1)*(full//((1<<36)-1))
    return ((A&m)<<u)|((A&~m)>>(36-u))

T=list(product(range(6),range(1,36,6)))
def step(A,v,u):return A|move(A,v,u)|move(A,(-v)%6,36-u)

def visit(A,start,k):
    counts[k]+=1
    if k==11 and not witness:
        witness.extend(path)
    for i in range(start,len(T)):
        v,u=T[i]
        B=step(A,v,u)
        if not B&forbidden:
            path.append((v,u))
            visit(B,i,k+1)
            path.pop()

if __name__=='__main__':
    for a,b in product(range(6),range(36)):
        for v,u in T:
            expected=sum(mask((a+j*v)%6,(b+j*u)%36) for j in (-1,0,1))
            assert step(mask(a,b),v,u)==expected
    counts=[0]*13
    witness=[]
    path=[(0,1)]
    visit(step(1,0,1),0,1)
    print('surviving normalized lists at lengths 1 to 12',counts[1:])
    assert counts[12]==0 and len(witness)==11
    B={(0,0)}
    for v,u in witness:
        B={((a+j*v)%6,(b+j*u)%36) for a,b in B for j in (-1,0,1)}
    assert not B.intersection({(0,6),(0,30)})
    print('eleven can fail',witness)
