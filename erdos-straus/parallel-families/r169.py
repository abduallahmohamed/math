"""Verify the exact factor profiles at 111 for the 169 family."""
from fractions import Fraction
from math import prod
from pathlib import Path
from sympy import divisors, jacobi_symbol

q, g = 111, 70
D = {h % q for h in divisors(g*g)}
T = {r for r in range(q) if jacobi_symbol(r,q) == -1
     and all((4*h*r+1)%q and (h*r+g)%q for h in D)}
assert T == {13,82,91,94}
assert {r for r in range(q) if jacobi_symbol(r,q)==-1} == {
    r for r in range(q) if r%3 and pow(r,18,37)==(36 if r%3==1 else 1)}

def miss(A):
    E = D
    for r in A:
        E = {h*r**j % q for h in E for j in (0,1,2)}
    return 83 not in E and -g*prod(A)%q not in E

def profiles():
    out = set()
    for x in T:
        choices = T | {y for y in range(2,q) if jacobi_symbol(y,q)==1 and x*y%q in T}
        for y in choices-{73}:
            assert not miss((x,)+(y,)*4)
        def extend(A, rest):
            out.add(tuple(sorted(A)))
            for i,y in enumerate(rest):
                if y==73 and A.count(y)==2:
                    continue
                B=A+(y,)
                if miss(B):
                    extend(B,rest[i:])
        assert miss((x,))
        extend((x,),sorted(choices))
    return out

def verify():
    actual = profiles()
    expected = {(82,), (13,), (13,67), (13,94,94), (67,94), (94,94,94),
                (13,67,94), (13,82), (13,94,94,94), (13,94)}
    for n in (0,1,2):
        for pair in ((91,), (94,), (91,91), (91,94), (94,94)):
            expected.add(tuple(sorted(pair+(73,)*n)))
    assert actual == expected
    by_residue = {}
    for A in actual:
        assert 4*g*prod(A)%3 == 1
        by_residue.setdefault(4*g*prod(A)%37,[]).append(A)
    for b,group in sorted(by_residue.items()):
        print(b, sorted(group))
    assert set(by_residue)=={1,13,14,20,21,24,36}
    assert {b for b in by_residue if pow(b,18,37)==36} == {13,14,20,24}
    assert 73**2%111==1 and 4*g*67%111==1

def controls():
    # Project helpers open data files relative to the research directory.
    import os, sys
    base=Path(__file__).resolve().parents[1]/'research-2026-12-15'
    sys.path.insert(0,str(base))
    old=Path.cwd()
    try:
        os.chdir(base)
        from six_certificate import solve, cert, ff
        from families import triple
        print("outside the paired test",triple(22878912169,5,(37,5,91)))
        for p,win in ((22878912169, False),(28935533929, True)):
            cert(p)
            assert (p%840,p%37,p%16)==(169,20,9) and solve(p) is None
            N,M=(p+111)//4,(111*p+1)//4
            for W in (N,M):
                A=ff(W//g)
                assert W==g*prod(A)
                print(p, W, A, [r%q for r in A])
                for target in {83,-W%q}:
                    h=next((v for v in divisors(W*W) if v%q==target),None)
                    assert bool(h)==win
                    if not h:continue
                    if target==83:
                        f,Q=(q,(4*h+1)//q) if W==N else ((4*h+1)//q,q)
                        B,C=(p+f)//4,(p*Q+1)//4
                        assert B*B%h==0
                        xyz=(B,B*C//h,p*C)
                    else:
                        assert W==N
                        xyz=(W,p*((W+h)//q),p*((W+W*W//h)//q))
                    assert sum(Fraction(1,v) for v in xyz)==Fraction(4,p)
                    print('hit',h,xyz)
        for p in range(169,169+840*74,840):
            if p%37==24:triple(p,3,(13,1,5))
            if p%37==14 and p%16==9:triple(p,6,(4,37,23))
    finally:
        os.chdir(old)

if __name__=='__main__':
    verify()
    controls()
