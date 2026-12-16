"""Decide the finite divisor obstruction left by the stripped linear forms.
This checks residues only. Simultaneous primality is conjectural.
"""
from math import gcd, prod
from sympy.ntheory.modular import crt
from thirteen_levels import residues

powers={2:7,3:4,5:2,7:2,11:2,17:2,19:2,23:1,29:1,31:1}
C=prod(l**a for l,a in powers.items())
L=C*C*13**4
P=int(crt([C*C,13**4],[1+C,2])[0])
I=pow(P,-1,L)


def forms(p):
    assert gcd(p,L)==1 and gcd(p-1,L)==C
    assert p%13 in (2,7)
    tests=[(1,0,1),(1,-1,C),(1,13,14),(13,1,14)]
    for q in range(3,40,4):
        for a,b in [(1,-q),(1,q),(q,1)]:
            e=gcd(a*p+b,L)
            assert 13*C%e==0 and (a*p+b)%e==0
            assert gcd((a*p+b)//e,L)==1
            if b<0:
                assert e==(q-1)//gcd(q-1,13)*(13 if (p-q)%13==0 else 1)
            else:
                assert e==(q+1)*(13 if (a*p+b)%13==0 else 1)
            tests.append((a,b,e))
    assert len(tests)==34
    for a,b,e in tests:
        assert L%e==0 and gcd((a*p+b)//e,L)==1
        assert all(a*(L//e)%l==0 for l in powers.keys()|{13})
    print('branch mod 169, period, total linear forms',p%169,L,len(tests))


def items(parts,i=0,t=1):
    if i==len(parts):
        yield t
        return
    r,e=parts[i]
    for _ in range(e+1):
        yield from items(parts,i+1,t)
        t*=r


def scan():
    parts=[(l,2*a-(2 if l==2 else 0)) for l,a in powers.items()]+[(13,1)]
    assert prod(l**e for l,e in parts)==13*C*C//4
    count=small=0
    A,B=L-P,L-I
    for t in items(parts):
        count+=1
        m=52*t
        X=1+m*t
        for h in (A%m,B%m):
            if h*h<=X:
                small+=1
                if X%h==0:
                    raise AssertionError((t,h,X//h))
    assert count==prod(e+1 for _,e in parts)
    print('t values, small candidates, hits',count,small,0)


if __name__=='__main__':
    for p in (P,I):
        forms(p)
        residues(p%13**4)
    scan()
