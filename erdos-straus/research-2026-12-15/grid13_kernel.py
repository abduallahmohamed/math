"""Exact replay of the squarefree filter and the independent divisor rules."""
from math import gcd,isqrt,prod
from subprocess import run
from sys import argv
from sympy import isprime,divisors,factorint
from promotion import lucas
from monotone_seed import info,step,check

P=[p for p in range(1081,10**9,1560)
   if all(pow(p,r//2,r)==1 for r in [7,11,19,23,31]) and isprime(p)]
assert len(P)==4096
res=run([argv[1]],input=''.join(f'{p}\n' for p in P),capture_output=True,text=True,check=True)
rows=[list(map(int,a.split())) for a in res.stdout.splitlines()]
assert [r[0] for r in rows]==P
for p,f,Q,s,R,t in rows:
    lucas(p)
    assert next(d for d in range(3,40,4) if pow(d,p//2,p)==p-1)==39
    N,M,H,e,g=info(p,f,Q)
    assert f<p and Q%52==19 and not e and R==g and H==R*t
    assert all(i==1 for i in factorint(s).values())
    a=isqrt(H//s)
    G=gcd(M,(Q+1)*(2*Q+1)//4)
    assert H==s*a*a and M%(s*a)==0 and G%s==0 and (f+2*Q+3)%(4*s)==0
    den=check(p,f,Q)
    if R%13:
        f=4*den[1]-p
        assert check(p,f,Q)==(den[1],den[0],den[2])
    assert f%52==11 and step(p,(f+52,Q+52),13,1)==(f,Q)
print('eligible and replayed',len(rows),'squarefree parts used',sorted({r[3] for r in rows}))
# Independent enumeration at the first control. All H|N^2 with sf(H)=s
# are s*a^2, N=s*a*c. Allow either a or c to be the smaller factor.
p=155521
def smaller(s):
    result=set()
    for b in range(1,isqrt((p-1)//(2*s))+1):
        for u in range(max(b,p//(4*s*b)+1),(p-1)//(2*s*b)+1):
            f=4*s*b*u-p
            for a in {u,b}:
                Q,rem=divmod(4*s*a*a+1,f)
                if not rem:
                    check(p,f,Q)
                    result.add((f,Q))
    return sorted(result)
assert not smaller(13)
assert [x for x in smaller(26) if x[1]%52==19]==[(63,799),(7759,33039)]
print('no exit with s=13 for',p,'s=26 hits',smaller(26))
# Exact residue transitions. An unused factor may be skipped. Dropping
# inactive occurrences is valid for avoiding a target and its complement.
def classify(n,base,total,want,expected,sharp):
    against={want,total*pow(want,-1,n)%n}
    active=[r for r in range(1,n) if gcd(r,n)==1 and
            want in {pow(r,i,n) for i in range(1,13)}]
    S={(frozenset(divisors(base)),base)}
    counts=[]
    while S:
        counts.append(len(S))
        T=set()
        for B,z in S:
            for r in active:
                C=B|{r*b%n for b in B}
                if against.isdisjoint(C):T.add((C,r*z%n))
        S=T
    assert counts==expected
    B=set(divisors(base))
    for r in sharp:
        assert r in active
        B|={r*b%n for b in B}
    assert len(sharp)==len(counts)-1 and base*prod(sharp)%n==total and against.isdisjoint(B)
    print('modulus, base, targets, counts',n,base,sorted(against),counts)
classify(52,1,7,29,[1,14,95,380,722,570,275,144,69,23,5],[41,41]+[33]*7+[3])
classify(52,7,7,29,[1,12,66,158,156,98,50,19,3],[43,23,15,15,15,7,7,7])
classify(104,45,15,25,[1,19,149,381,277,80,9],[89]*5+[83])
for p in [66102961,214571281,93490321]:
    assert p%1441440==1238161
    lucas(p)
    assert next(d for d in range(3,40,4) if pow(d,p//2,p)==p-1)==39
    W=[]
    for m in (1,2):
        for f in divisors(13*p+m):
            if (p+f)%(52*m):continue
            H=13*(p+f)//(4*m)
            Q=(4*H+1)//f
            assert Q%52==19 and info(p,f,Q)[2]==H
            assert step(p,(f+52,Q+52),13,1)==(f,Q)
            check(p,f,Q)
            W.append((m,f,Q))
    print('p and (m,f,Q)',p,W)
    assert bool(W)==(p!=66102961)
