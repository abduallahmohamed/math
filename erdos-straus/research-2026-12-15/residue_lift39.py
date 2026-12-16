from math import gcd
from functools import lru_cache
from itertools import product
from collections import Counter
from sympy import divisors

@lru_cache(None)
def divs(n):
    return tuple(divisors(n))

def win(p,L,f,M=False):
    z=(p*f+1 if M else p+f)//4
    g=gcd(z,L//4)
    r=z//g
    for h in divs(g*g):
        for s in (1,r,r*r):
            if (4*h*s+1)%f==0:return h,s

def get(base,extra=(2,3,7,11,19,23,31),alllabels=True):
    L=1560
    curr=[base]
    for l in extra:
        old=L
        L*=l
        labels=list(range(3,40,4))
        if alllabels:labels+=[d for d in divs(L) if d>39 and d%4==3 and d%13==0]
        nxt=[]
        for a in curr:
            for j in range(l):
                p=a+j*old
                if gcd(p,l)!=1 or l in (7,11,19,23,31) and pow(p,l//2,l)!=1:continue
                if any((L%f==0 and win(p,L,f)) or win(p,L,f,True) for f in labels): continue
                nxt.append(p)
        curr=nxt
        print('base,l,L,count',base,l,L,len(curr),flush=True)
    return L,curr

if __name__=='__main__':
    for b in (1081,241):
        L,pool=get(b,(2,3,7,11,19,3,23,31))
        print(Counter((p%9,p%11,p%7,p%19) for p in pool).most_common(20))
