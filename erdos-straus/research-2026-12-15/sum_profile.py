"""Admissibility and whole-cofactor tests for every b+k | 720."""
from profile_block import *
from sympy import primerange
from random import Random
from math import prod
T=48*step
a0=33596238684241
pairs=[(b,d-b) for d in divs(720) for b in range(1,d) if gcd(d,b)==1]
primes=list(map(int,primerange(2,744)))
def start(a):
    F=cert(a,T)
    assert F and gcd((a-1)//720,T)==1 and gcd((a+1)//26,T)==1
    F=F+[(720,(a-1)//720,T//720)]
    return [(r,[i for i in range(r) if all((y+i*z)%r for h,y,z in F)]) for r in primes if T%r]
def lift(a,allowed,rng):
    m=T;x=a
    for r,options in allowed:
        n=rng.choice(options) if rng else options[0]
        x+=m*((a+n*T-x)*pow(m,-1,r)%r)
        m*=r
    return x,m

def part(u,P):
    h=gcd(u,P)
    while True:
        w=gcd(u//h,P)
        if w==1:return h
        h*=w

def misses(a,P):
    bad=[]
    for b,k in pairs:
        u=a*b+k;h=part(u,P)
        m=4*b*k
        if any((d+a)%m==0 or (u//d+a)%m==0 for d in divs(h)):
            bad.append((b,k,h))
    return bad
if __name__=='__main__':
    allow=start(a0)
    print('pairs',len(pairs))
    for seed in [None,0,1,2,3,4]:
        a,P=lift(a0,allow,Random(seed) if seed is not None else None)
        bad=misses(a,P)
        print(seed,len(bad),bad[:12],flush=True)
