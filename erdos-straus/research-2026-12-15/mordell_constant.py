from mordell_cover import *
from sympy import divisors
from itertools import product
@lru_cache(None)
def table():
    K={}
    for ex in product((0,1,2),repeat=len(P)):
        H=prod(r**e for r,e in zip(P,ex))
        g=prod(r for r,e in zip(P,ex) if e)
        for f in divisors(4*H+1):
            if f%4==3:K.setdefault(g,{}).setdefault(-f%(4*g),(f,(4*H+1)//f,H))
    B={}
    for g in divs(P):
        for a in divisors(g):
            b=g//a
            if a>b:break
            for Q in divisors(a+b):
                if Q%4==3:
                    B.setdefault(g,{}).setdefault(-pow(Q,-1,4*g)%(4*g),(a,b,Q))
    return K,B

def flags(p):
    for T in table():
        yield next((z for g,S in T.items() if (z:=S.get(p%(4*g)))),None)
if __name__=='__main__':
    print([sum(map(len,t.values())) for t in table()])
    for a in C:
        counts=Counter()
        for p in range(a,L,840):
            if gcd(p,L)>1 or mask(p):continue
            x,y=flags(p)
            if x or y:assert not all(pow(p,r//2,r)==1 for r in P[4:])
            counts[bool(x)+2*bool(y)]+=1
        print(a,counts,flush=True)
