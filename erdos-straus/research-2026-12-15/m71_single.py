"""Exact coverage for a fixed f and factor-dependent H=h*z^i on a whole reduced progression."""
from m71_uniform import gcd,ds,crt,lru_cache
from sympy import primerange
from math import prod
L=2453760
B=L//4
assert B==64*27*5*71
@lru_cache(None)
def tails(g,bound):
    # f=g*t, g=gcd(f,L). Cost is number of z options divided by maximal square-root multiplicity.
    rlist=[(r,r) for r in [3,5,71] if g%r==0 and (L//g)%r!=0]
    rlist+=[(r,(r-1)//2) for r in primerange(7,2*bound+2) if r!=71]
    rlist.sort(key=lambda x:x[1])
    out=[]
    def add(t,i,left):
        out.append(t)
        for j in range(i,len(rlist)):
            r,c=rlist[j]
            if c>left:break
            v=r
            while c<=left:
                add(t*v,j+1,left//c)
                c*=r;v*=r
    add(1,0,bound)
    return out

def scan(a):
    tried=0;good=[]
    for n in ds(B):
        for g in ds(L//256):
            if gcd(g,n)>1:continue
            z=a*pow(4*n,-1,g)%g
            options=[(h,i) for h in ds(n*n) for i in (1,2) if (4*h*z**i+1)%g==0]
            if not options:continue
            for t in tails(g,len(options)):
                f=g*t
                if f%4!=3 or gcd((a+f)//4,B)!=n:continue
                assert gcd(f,L)==g and gcd(f,n)==1
                tried+=1
                if all(any((4*h*w**i+1)%f==0 for h,i in options) for w in range(z,f,g) if gcd(w,f)==1):
                    good.append((f,n,g))
    print(a,'candidates',tried,'covered',good,flush=True)
    return good

if __name__=='__main__':
    for x in [7,61]:
        for w in [4,7,13,16,22,25]:
            a= int(crt([71,256,27,5],[x,57,w,1])[0])
            scan(a)
