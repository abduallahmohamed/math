"""Polynomial exits for unrestricted squarefree parts in refinements of a single progression."""
from signed_arc43 import a,P
from math import gcd,isqrt
from functools import lru_cache
from sympy import divisors, factorint
from signed_escape import use

@lru_cache(None)
def ds(x):return tuple(divisors(x))
def f_rules(p,L):
    for f in ds(L//(L&-L)):
        if f%4!=3:continue
        C=gcd((p+f)//4,L//4)
        if (C*f)%43:continue
        for h in ds(C*C):
            if (p*h+C)%f==0:yield ('F',f,C,h)
            if (p*p+4*h)%f==0:yield ('Y',f,C,h)

def other(p,L):
    assert L%43==0 and L%1849
    for t in ds(L//172):
        T=43*t
        q=-pow(p,-1,4*T)%(4*T)
        if q<=T+1:
            # A+B multiple of q with A*B=T. Try only A<=B.
            ub=isqrt(T) if q<=2*isqrt(T)+1 else (2*T)//q
            for h in range(1,ub+1):
                if T%h==0 and (h+T//h)%q==0:yield ('Q',q,T,h)
                if h>300:
                    for j in divisors(T):
                        if j>ub:break
                        if j>h and (j+T//j)%q==0:yield ('Q',q,T,j)
                    break
        v=4*T*t
        for f in (-p%(4*T),q):
            lim=v//(f*f-1)
            if lim==0:continue
            # g == -v mod f must divide t. A squarefree restriction is unnecessary.
            if lim<=200*f:
                for g in range((-v%f) or f,lim+1,f):
                    if t%g==0:
                        H=v//(4*g)
                        yield ('H',f if (p+f)%(4*T)==0 else (4*H+1)//f,T,H)
            else:
                for g in divisors(t):
                    if g>lim:break
                    if (v+g)%f==0:
                        H=v//(4*g)
                        yield ('H',f if (p+f)%(4*T)==0 else (4*H+1)//f,T,H)


def replay():
    L=47*P
    residues={i*i%47 for i in range(1,47)}
    ns=set(range(1,47))-residues
    C=1512
    assert {h%47 for h in ds(C*C)}==residues and C%47 in residues
    rules={c:('F',47,C,next(h for h in ds(C*C) if (h*c+C)%47==0)) for c in ns}
    rules.update({6:('H',511,20210,101050),7:('H',9111,373885,650186015),
                  25:('Y',2231,36074850,19947270)})
    assert len(rules)==26
    for c,rule in sorted(rules.items()):
        z=a+P*((c-a)*pow(P,-1,47)%47)
        code,f,T,h=rule
        assert z%47==c and z%P==a
        assert L%(4*T)==(z+f)%(4*T)==T*T%h==0 and f%4==3
        if code=='H':assert (4*h+1)%f==0
        else:
            assert L%(4*T*f)==0 and gcd(T,f)==1
            if code=='F':assert (z*h+T)%f==0
            else:assert (z*z+4*h)%f==0
        for p in (z,z+L):
            start,e,r,end=use(p,rule)
            assert end[0]==f
        print(c,rule)
    print('outside these rules',sorted(residues-rules.keys()))

if __name__=='__main__':replay()
