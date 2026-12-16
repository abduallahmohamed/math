"""Verify the two one-sided criteria and every returned witness."""
from math import gcd
from subprocess import run
from sys import argv
from sympy import isprime
from monotone_seed import info,step,check
from promotion import lucas

P=[p for p in range(1081,10**9,1560)
   if all(pow(p,r//2,r)==1 for r in [7,11,19,23,31]) and isprime(p)]
assert len(P)==4096
def entries(program,ps):
    return run([program],input=''.join(f'{p}\n' for p in ps),capture_output=True,
               text=True,check=True).stdout.splitlines()
rows=entries(argv[1],P)
assert len(rows)==2*len(P)
miss={169:set(),1:set()}
for i,p in enumerate(P):
    lucas(p)
    assert next(d for d in range(3,40,4) if pow(d,p//2,p)==p-1)==39
    for j,d in enumerate((169,1)):
        a,b,status,*rest=rows[2*i+j].split()
        assert (int(a),int(b))==(p,d)
        z=52 if d==169 else 4
        if status=='exhausted':
            assert list(map(int,rest))==[(19*p+1)//(19*z-4*d)]
            miss[d].add(p)
            continue
        k,f,Q=map(int,rest)
        assert status=='hit' and Q%52==19
        N,M,H,e,R=info(p,f,Q)
        assert H==d*k and (p+f)%(z*k)==0 and not e and 13%(H//R)==0
        if d==169:
            m=N//(13*k)
            assert (13*p+m)%f==0 and (p+f)%(52*m)==0
            y=M//(13*k)
            assert M==13*k*y and (y+13)%Q==0
        else:
            assert M%H==0 and (M//H+1)%Q==0
        den=check(p,f,Q)
        if R%13:
            f=4*den[1]-p
            assert check(p,f,Q)==(den[1],den[0],den[2])
        assert f%52==11 and step(p,(f+52,Q+52),13,1)==(f,Q)
        if p in [1489321,450967441]:
            print('p,d,k,original f,Q,legal last target f',p,d,k,4*den[0]-p,Q,f)
assert not miss[1]&miss[169] and (len(miss[169]),len(miss[1]))==(51,69)
print('eligible, misses for d=169, d=1, both',len(P),len(miss[169]),len(miss[1]),0)
# Independent normalized replay to the first narrow failure of the 169 arm.
ps=[p for p in P if p%1441440==1238161]
lines=entries(argv[2],ps)
assert lines[-1]=='miss 450967441' and min(set(ps)&miss[169])==450967441
for p,line in zip(ps,lines[:-1]):
    a,m,f,Q=map(int,line.split())
    assert a==p and (p+f)%(52*m)==0 and (13*p+m)%f==0 and Q%52==19
    check(p,f,Q)
print('first narrow miss for d=169 after',len(lines)-1,'successes',lines[-1])
short=entries(argv[3],sorted(miss[1]))
assert len(short)==len(miss[1])
largest=(0,0)
for p,line in zip(sorted(miss[1]),short):
    a,m,k,f,Q=map(int,line.split())
    assert p==a and m*m<=p and m%13 and f==52*m*k-p and f*Q==676*k+1
    assert Q%52==19 and step(p,(f+52,Q+52),13,1)==(f,Q)
    check(p,f,Q)
    largest=max(largest,(m,p))
print('B misses covered by A with m*m<=p',len(short),'largest first m and p',largest)
