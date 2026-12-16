"""Verify the decreasing parent construction and identities at adjacent slow steps."""
from math import gcd
from closure_check import P
from shared13 import cert

def parents(p,n):
    r=p%n;s=pow(p,-1,n)
    yield 1,n-r
    yield n-s,1
    if r*s>n+1:
        a,c=divmod(n,r)
        j=r-c
        assert c>0 and j*s>=n+1+a
        assert (n-a*c)*r==n*j+c*c and (n-a*c)*r*s>=n*n
        yield a,c

def choose(p,n):
    ps=list(parents(p,n))
    for x,y in ps:
        assert 1<=x*y<n and (x*p+y)%n==0
    # Above p^(3/4) take the ordinary remainder step. In the middle
    # take the n-r step on the exceptional adjacent-pair branch.
    if n**4>p**3:return ps[0]
    r=p%n;s=pow(p,-1,n)
    if n*n>=p and r*s==n+1 and (4*max(r,s))**4*p<n**4:return ps[0]
    return min(ps,key=lambda v:v[0]*v[1])

def path(p,a,c):
    assert 0<a*c<p
    out=[(a,c)]
    while a*c>1:
        a,c=choose(p,a*c)
        out.append((a,c))
    out.reverse()
    for (x,y),(a,c) in zip(out,out[1:]):
        assert (x*p+y)%(a*c)==0 and x*y<a*c
    return out

def adjacent(p,n):
    a,r=divmod(p,n);s=pow(p,-1,n)
    m=n-r
    if r*s!=n+1 or m<2:return False
    t,R=divmod((a+1)*r,m)
    S=pow(p,-1,m)
    if R*S!=m+1:return False
    b=a+1-t*(s-1)
    assert m==r*(s-1)-1 and R==b*r+t
    assert t*(s-1)%R==0 and (p+b+t-1)%R==0
    assert p==(t*(s-1)+b-1)*(r*s-1)+r
    return min(b,t)>0

if __name__=='__main__':
    # The relaxed test exercises consecutive rs=n+1 cases even when
    # the asymptotic small-remainder threshold is not satisfied.
    assert adjacent(137,15)
    for p in [73,137,241,2521,5449]:
        cert(p)
        pairs=sum(adjacent(p,n) for n in range(2,p))
        lengths={1:0}
        for n in range(2,p):
            a,c=choose(p,n)
            lengths[n]=1+lengths[a*c]
        print('p, all products tested, longest selected path, relaxed adjacent pairs',
              p,p-1,max(lengths.values()),pairs)
    cert(P)
    for a,c in [(1,5),(5,1),(1,(P-1)//4),(5,(P-1)//20)]:
        walk=path(P,a,c)
        print('large control, endpoint, moves',(a,c),len(walk)-1)
