"""First composite nonsquare label F=3v. Check the short relation and sharp examples."""
from itertools import combinations_with_replacement,combinations
from math import gcd
from common_prime import signed,cert,ff,divs
from retained_prime import nu
def small(v):
    cert(v)
    q=3*v
    h=(v-1)//4
    active=[x for x in range(1,q) if gcd(x,q)==1 and x<pow(x,-1,q) and pow(x,4,q)!=1]
    def relation(R):
        return any(t!=1 and pow(t,h,q)==1 for t in signed(R,q))
    def some(R):
        return any(relation(T) for T in combinations(R,4))
    # A shorter word can be padded by unused terms.
    size4=[R for R in combinations_with_replacement(active,4) if not relation(R)]
    assert size4
    bad=set(size4)
    assert not any(all(T in bad for T in combinations(R,4)) for R in combinations_with_replacement(active,5))
    print(q,'4-term lists without a productive subword up to inversion',len(size4),'example',size4[0])
    assert not some(size4[0])

def case(p):
    cert(p)
    v=nu(p)
    f=3*v
    assert v%8==5 and p%24==1 and next(t for t in range(3,f+1,4) if pow(t,p//2,p)==p-1)==f
    h=(v-1)//4
    N=(p+f)//4
    R=ff(N//2)
    assert N%2==0
    K={x for x in range(1,f) if pow(x,h,f)==1}
    target=-p%f
    assert sum(target*pow(2,i,f)%f in K for i in (1,-1))==1
    win=target in signed([2]+R,f)
    assert win==any((4*H+1)%f==0 for H in divs(N*N))
    a=sum(pow(t,4,f)!=1 for t in R)
    if not win:
        assert h>1 and not K<=signed(R,f)
        if len(set(ff(h)))==1 and len(ff(h))==1:assert a<=2*h-2
    print('p F residual active exit',p,f,R,a,win)
    return a,win
if __name__=='__main__':
    small(13)
    small(29)
    assert case(1873)[1] and case(19441)[1]
    assert not case(91249)[1]
    assert case(355609)==case(451609)==(4,False)
