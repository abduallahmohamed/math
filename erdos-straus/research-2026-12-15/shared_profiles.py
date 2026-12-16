"""Six-label hypothesis and two quadratic divisor tests. Run with assertions enabled."""
from ast import literal_eval
from pathlib import Path
from itertools import combinations
from math import gcd
from sympy import isprime, factorint
from prefix_exit import ff,cert,check,divs
from shared13 import reach
from lift_gap import S,base

period=S*19*37
children=sorted(v for row in Path('join_gap.log').read_text().splitlines() if row.startswith('parent') for v,bad in literal_eval(row[row.index('['):]) if not bad)
assert len(children)==162
examples=[486814496401,6726198527281,9779537305441,142872726069361]

def sides(p,q):
    yield (p+q)//4, -p%q
    yield (p*q+1)//4, -1%q

def direct(p,q):
    for w,t in sides(p,q):
        b=next((h for h in divs(w*w) if (4*h+1)%q==0),None)
        assert (b is not None)==(t in reach(q,ff(w)))
        yield b

def quadratic(p,Y):
    T=p*p+4*Y
    f=next((u for u in divs(T) if (u+p)%(4*Y)==0),None)
    if f:
        h=((p+f)//4)**2//Y
        assert (4*h+1)%f==0
        check(p,f,(4*h+1)//f)
    return f

def verify(p):
    cert(p)
    assert p%period in children
    assert all(list(direct(p,q))==[None,None] for q in (11,19,23))
    A,B,U,V,C,D=( (p+11)//12,(p+23)//24,(11*p+1)//12,(23*p+1)//24,(p+19)//20,(19*p+1)//20 )
    g=[(i,j,gcd(i,j)) for i,j in combinations([A,B,U,V,C,D],2) if gcd(i,j)>1]
    assert g=={2:[(A,D,13)],7:[(U,C,13)],12:[]}[p%13]
    R=(p*p+44)//45
    log={pow(3,j,44):j for j in range(10)}
    L=sum(log[r%44] for r in ff(R))
    u,v=quadratic(p,11),quadratic(p,23)
    assert L%10==4 and (L==4)==(u is None)
    first=next((q,(4*h+1)//q) for q in range(3,200,4) if (h:=next(direct(p,q))))
    check(p,*first)
    print('p,parent,mod13,weight,f11,f23,control',p,p%S,p%13,L,u,v,first,flush=True)
    return u,v

def hunt(bound):
    for k in range(bound):
        for a in children:
            p=a+k*period
            if not isprime(p):continue
            if any(t in reach(q,[int(r) for r,e in factorint(w).items() for _ in range(e)])
                   for q in [11,23,19] for w,t in sides(p,q)):continue
            if quadratic(p,11) or quadratic(p,23):continue
            assert verify(p)==(None,None)
            return p
    print('inconclusive',bound)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    for i,p in enumerate(examples):
        assert p%S==base[i]
        verify(p)
    assert all(list(direct(examples[-1],q))==[None,None] for q in [3,7,15])
    hunt(400)
