from math import prod,gcd
from functools import lru_cache

@lru_cache(maxsize=200000)
def ds(n):
    if n==1:return (1,)
    d=2
    while d*d<=n and n%d:d+=1
    if d*d>n:return (1,n)
    z=n
    while z%d==0:z//=d
    return ds(n//d)+tuple(a*(n//z) for a in ds(z))

def part(n,S):
    out=1
    for l in S:
        while n%l==0:
            n//=l
            out*=l
    return out

def seek(S,K,inverse=False):
    for f in range(3,K+1,4):
        B=part(f,S)
        if B==1:continue
        A=f//B
        # p=1 mod A and p=2 or 1/2 mod B
        p=(1+A*pow(A,-1,B))%f
        if inverse:p=pow(p,-1,f)
        g=(f+1)//4//part(f+1,S)*part(2*f+1 if inverse else f+2,S)
        if g+1<A:continue
        for x in ds(g):
            y=(-p*x)%f
            if y>g//x or g%(x*y):continue
            a=gcd(x,y)
            return f,x//a,y//a
if __name__=='__main__':
    for S in [(11,13),(11,13,71),(11,13,71,7),(11,13,71,7,19)]:
        for inv in [False,True]:
            print(S,inv,seek(S,500000,inv),flush=True)
