"""Enumerate possible first H in order, inclusive of all ties. Stop on a failure."""
from math import gcd
from sympy import primerange
from retained_prime import divs,cert
from monotone_seed import check
from shared13 import ff
from collections import Counter

def scan(X,L):
    live={p for p in primerange(73,X+1) if p%24==1}
    for h in range(1,L+1):
        r=1
        for t,v in Counter(ff(h)).items():r*=t**((v+1)//2)
        if r==h and h>X//2:continue
        ties={}
        for f in divs(4*h+1):
            if f%4!=3 or f>=X:continue
            q=(4*h+1)//f
            if q%4!=3:continue
            p0=-f%(4*r)
            p0+=4*r*max(0,(f-p0)//(4*r)+1)
            for p in range(p0,X+1,4*r):
                if p not in live: continue
                u=gcd((p+f)//4,h)
                ties.setdefault(p,[]).append((f,q,u,h//u))
        for p,rows in sorted(ties.items()):
            live.remove(p)
            if all(b>=min(f,q) for f,q,u,b in rows):
                cert(p)
                for f,q,u,b in rows:check(p,f,q)
                print('minimum failure',p,h,rows)
                return
        if not live:break
    print('no witness through',X,h,'unresolved',len(live))

if __name__=='__main__':scan(500000,25000)

def progression():
    # Force N_11 divisible by 13² and p=1 mod 24. Sieve out all smaller H.
    from sympy import isprime
    a,m=2017,4056
    avoid=[]
    for h in range(1,2197):
        r=1
        for t,v in Counter(ff(h)).items():r*=t**((v+1)//2)
        g=gcd(m,4*r)
        mod=4*r//g
        for f in divs(4*h+1):
            if f%4==3 and (a+f)%g==0:
                avoid.append((mod,-((a+f)//g)*pow(m//g,-1,mod)%mod))
    avoid.sort()
    for i in range(3,100000):
        if all(i%z!=w for z,w in avoid) and isprime(a+i*m):return a+i*m
    raise ValueError('no witness in progression')

def replay(p):
    from inverse_defect import defect,info
    cert(p)
    rows=[]
    for h in range(1,2198):
        for f in divs(4*h+1):
            if f%4!=3 or ((p+f)//4)**2%h:continue
            q=(4*h+1)//f
            check(p,f,q)
            u=info(p,f,q)[4]
            rows.append((h,f,q,u,h//u,defect(p,u)))
    print('all exits through 2197',p,rows)
    assert rows==[(2197,11,799,169,13,(11,123,2))]
    assert defect(p,403)==(1103,19,13)
    print('zero lift at 403',check(p,1103,19))

if __name__=='__main__':
    witness=progression()
    assert witness==6305041
    replay(witness)
