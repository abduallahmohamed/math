"""Three axes with unequal cutoffs. Check all F2 rows up to A,B symmetry."""
from math import prod,isqrt,gcd
from collections import Counter
from sys import argv
import subprocess
from sympy import isprime
from shared13 import ff
from fixed_d_axes import verify,rows
from dual import triple

def factors64(nums):
    assert all(0<n<2**64 for n in nums)
    data=subprocess.check_output([argv[1]],input=''.join(str(n)+'\n' for n in nums),text=True)
    lines=data.splitlines()
    assert len(lines)==len(nums)
    for n,line in zip(nums,lines):
        f=list(map(int,line.split()))
        assert prod(f)==n and all(isprime(r) for r in f)
        yield f

def ds(f):
    a=[1]
    for r,e in Counter(f).items():
        a=[d*r**i for i in range(e+1) for d in a]
    return a

def check(p,D=143,U=5000000,V=50000000):
    m=4*D
    assert gcd(p,m)==1 and isprime(p) and 1<=U<p and 1<=V<p
    def record(q,a,c):
        b=q*c-a
        if b<a:return
        row=q,a,b,c,D
        verify(p,2,row)
        triple(p,2,(a,b,q))
        ans.append(row)
    ans=[]
    for typ,off,lim in [('q',-pow(p,-1,m)%m,U),('d',-p%m,V)]:
        idx=range(off,lim+1,m)
        vals=[(p*t+1)//m if typ=='q' else (p+t)//m for t in idx]
        for t,fs in zip(idx,factors64(vals)):
            if typ=='q':
                W=(p*t+1)//m
                for a in ds(fs):
                    b=W//a
                    if a<=b and (a+b)%t==0:record(t,a,(a+b)//t)
            else:
                W=(p+t)//m
                for a in ds(fs):
                    q,r=divmod(m*a*a+1,t)
                    if not r and q>U:record(q,a,W//a)

    cap=isqrt((p+V+1)**2//(m*((U+1)*(V+1)-1)))
    print('bounds',p,U,V,'targets',len(range(-pow(p,-1,m)%m,U+1,m)),len(range(-p%m,V+1,m)),cap,flush=True)
    hard=0
    for c in range(1,cap+1):
        n=p*p+m*c*c
        den=m*c*c*(U+1)-3*p
        high=min(p,n//den) if den>0 else p
        trial=range(V+1+(-p-V-1)%(m*c),high+1,m*c)
        if len(trial)>2500:
            possible=ds(ff(n))
            hard+=1
        else:possible=[d for d in trial if n%d==0]
        for d in possible:
            if d<=V or d*d>n or (p+d)%(m*c):continue
            a=(p+d)//(m*c)
            q,r=divmod(1+m*a*a,d)
            assert not r
            if q>U:record(q,a,c)

    print("hard quadratic targets",hard)
    return ans

if __name__=='__main__':
    # Three positive controls, forcing the q, d and C parts respectively.
    for u,v in [(1000,430),(300,430),(300,100)]:
        control=check(3889,11,u,v)
        assert len(control)==1 and set(control)=={r for _,r in rows(3889,11,2)}
        print('positive control',len(control))
    p=240410682961
    assert check(p)==[]
    assert not list(rows(p,143,1))
    if '--full' in argv:assert not list(rows(p,143,2))
    print('p',p,'no F1 or F2 at D=143')
