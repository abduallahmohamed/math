"""Verify a grid witness for each eligible input. Supply compiled verifier as argv[1]."""
from math import gcd
from subprocess import run
from sys import argv
from sympy import isprime
from monotone_seed import check,info,step
from promotion import lucas

P=[p for p in range(1081,10**9,1560)
   if all(pow(p,r//2,r)==1 for r in [7,11,19,23,31]) and isprime(p)]
assert len(P)==4096
out=run([argv[1]],input=''.join(f'{p}\n' for p in P),capture_output=True,text=True,check=True)
rows=[list(map(int,s.split())) for s in out.stdout.splitlines()]
assert [r[0] for r in rows]==P
for p,f,Q in rows:
    lucas(p)
    assert next(d for d in range(3,40,4) if pow(d,p//2,p)==p-1)==39
    assert f<p and Q%52==19
    N,M,H,e,R=info(p,f,Q)
    assert not e and M%13==0
    den=check(p,f,Q)
    if R%13:
        f=4*den[1]-p
        assert check(p,f,Q)==(den[1],den[0],den[2])
    assert f%52==11 and step(p,(f+52,Q+52),13,1)==(f,Q)
    G=gcd(M,(p-1)*(p-2)//4)
    assert M//gcd(M,H)* (H//gcd(M,H))>0
    xy=(M//gcd(M,H))*(H//gcd(M,H))
    assert M%xy==0 and G%xy!=0
print('eligible and verified, first and last prime',len(P),P[0],P[-1])
print('every witness splits its residual')
