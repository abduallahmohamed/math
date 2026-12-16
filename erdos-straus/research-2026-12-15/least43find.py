"""One falsification only, with deterministic verification separate."""
from least43joint import F
from sympy import primerange, isprime, divisors
from math import gcd
small=list(primerange(2,10000))
allowed={1,2,3,4,8,9,12,14,16,17,18,21,24,27,28,32,34,36,37,42}
def allowed_whole(q,t):
    return {x for x in range(1,q) if not any((4*d*x**i+1)%q==0 for d in divisors(t*t) for i in range(3))}
good=allowed_whole(167,258)
def possible(n,q,t):
    R={(-pow(4*d,-1,q))%q for d in divisors(t*t)}
    S={1}
    for r in small:
        while n%r==0:
            n//=r
            S={x*pow(r,i,q)%q for x in S for i in range(3)}
            if S&R:return False
    return all(x*pow(n,i,q)%q not in R for i in range(3) for x in S) and (n==1 or isprime(n))
sieve=[]
for r in small:
    for x,b in F[:3]:
        if b%r:sieve.append((r,(-x*pow(b,-1,r))%r))
width=1000000
for base in range(0,100000000,width):
    flags=bytearray(b'\1')*width
    for r,i in sieve:
        j=(i-base)%r
        flags[j::r]=bytes((width-1-j)//r+1)
    for j in range(47):
        if (F[1][0]+F[1][1]*(base+j))%47 not in allowed:
            flags[j::47]=bytes((width-1-j)//47+1)
    for j in range(167):
        if (F[3][0]+F[3][1]*(base+j))%167 not in good:
            flags[j::167]=bytes((width-1-j)//167+1)
    k=flags.find(1)
    while k!=-1:
        i=base+k
        z,p,U,A,B=[x+b*i for x,b in F]
        if isprime(z) and isprime(p) and isprime(U) and possible(A,167,258) and possible(B,103,86):
            print('candidate',i,z,p,U,A,B)
            quit()
        k=flags.find(1,k+1)
    if base%10000000==0: print('through',base+width,flush=True)
