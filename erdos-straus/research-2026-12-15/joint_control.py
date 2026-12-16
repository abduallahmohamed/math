"""Integer checks for the shared-prime feedback graph. No guessed endpoint in controller."""
from fractions import Fraction
from math import gcd, isqrt, lcm
from shared13 import ff, cert
from d143 import ds
from first_pair import component

def state(p,f,d,q):
    assert d>0 and q>0 and d%4==q%4==3 and (p+d)%f==(p*q+1)%f==0
    n,v,h=(p+d)//f,(p*q+1)//f,(d*q-1)//f
    assert h==q*n-v and h>1
    w=(p*(p+d-q)-1)//f
    assert h==f*n*n-(2*p+d-q)*n+w and gcd(n,h)==gcd(n,w)
    e=n*n%h
    if not e:
        N,M,H=(p+d)//4,(p*q+1)//4,(d*q-1)//4
        assert N*M%H==0
        assert sum(Fraction(1,x) for x in [N,N*M//H,p*M])==Fraction(4,p)
    return gcd(n,h),e,h//gcd(h,n*n)

def fixed(p,f,delta):
    w,rem=divmod(p*(p+delta)-1,f)
    assert not rem and w
    out=[]
    for h in ds(ff(abs(w))*2):
        disc=delta*delta+4+4*f*h
        t=isqrt(disc)
        if t*t!=disc:continue
        d=(t+delta)//2;q=d-delta
        if (p+d)%f or (p*q+1)%f:continue
        if not state(p,f,d,q)[1]:out.append((d,q))
    return sorted(out)

def least(p,m):
    d=-p%m
    return d,pow(d,-1,m)

def closed():
    p=5449;cert(p);seen=set();todo=[1];period=1;rows=[]
    while todo:
        n=todo.pop()
        if n in seen:continue
        seen.add(n)
        d,q=least(p,4*n)
        a=(d*q-1)//(4*n)
        g,e,k=state(p,4,d,q)
        assert e and k>1 and a%k==0
        rows.append((n,a,k));period=lcm(period,4*n*a)
        todo.extend(ds(ff(a)))
    assert len(seen)==14 and 7 not in seen
    d,q=least(p,28);assert (d,q)==(11,23) and state(p,4,d,q)[1]==0
    period=lcm(period,d*q-1)
    assert period==49008960 and gcd(period,p)==1
    print('closed feedback class, period',p,period,'(n,A,defect)',sorted(rows))
    assert fixed(73,4,0)==[] and fixed(73,4,4)==[(7,3)]
    assert fixed(5449,4,0)==[]
    assert (-4)**2%8==0 and state(5,4,3,11)[1]==4

def steps(a,b,r,f):
    # Resolve the displacement in the two joint directions. Positive moves first.
    D,E=b[0]-a[0],b[1]-a[1]
    j=f*r
    assert D%j==E%j==0
    x,y=D//j,E//j
    moves=[(1,2*x-y),(2,y-x)]
    # x=(2x-y)+(y-x), y=(2x-y)+2(y-x).
    d,q=a
    for k,t in sorted(moves,key=lambda m:m[1],reverse=True):
        inc=j if t>0 else -j
        for _ in range(abs(t)):
            d+=inc;q+=k*inc
            yield (d,q)
    assert (d,q)==b

def route(p,f,start,b,r):
    assert r in ff(state(p,f,*b)[0])
    bridge=least(p,f*lcm(2,r))
    cur=start
    for end,z in [(bridge,2),(b,r)]:
        for dest in steps(cur,end,z,f):
            assert state(p,f,*cur)[0]%z==0 and dest[0]-cur[0] in (f*z,-f*z)
            assert (dest[1]-cur[1])//(dest[0]-cur[0]) in (1,2)
            yield dest
            cur=dest
    assert cur==b

def run(p,f):
    start=least(p,2*f)
    yield start
    if state(p,f,*start)[1]==0:return
    # Deterministic list of admissible cells from divisibility by one prime only.
    for d in range(-p%f,p+1,f):
        n=(p+d)//f
        for r in sorted(set(ff(n))):
            for q in range(least(p,f*r)[1],(f*n*n+1)//d+1,f*r):
                path=list(route(p,f,start,(d,q),r))
                if not path:continue
                for cell in path:
                    yield cell
                    if state(p,f,*cell)[1]==0:return
                for cell in reversed([start]+path[:-1]):
                    yield cell
                    if state(p,f,*cell)[1]==0:return

def controls():
    for p in (73,241,5449):
        cert(p)
        walk=list(run(p,4))
        for (d,q),(b,c) in zip(walk,walk[1:]):
            r=abs(b-d)//4
            assert r>1 and ff(r)==[r] and state(p,4,d,q)[0]%r==0
            assert abs(b-d)==4*r and c-q in (b-d,2*(b-d))
        vals=[state(p,4,*cell)[1] for cell in walk]
        assert not vals[-1] and all(vals[:-1])
        print('p, moves, endpoint, peak error',p,len(walk)-1,walk[-1],max(vals))
    assert all(state(241,4,d,q)[1] for d in range(3,23,4) for q in range(3,23,4))
    assert fixed(241,4,-12)==[(11,23)] and fixed(241,4,0)==[(23,23)]
    p=5065434566641;cert(p)
    start=(435,115)
    g,e,k=state(p,52,*start)
    r=max(ff(g));dest=tuple(z+52*r for z in start)
    assert (g,k,r)==(481,2,37) and dest==(2359,2039)
    assert fixed(p,52,320)==[dest]
    assert state(p,52,*dest)==(9250,0,1) and not state(p,4,*dest)[1]
    assert state(p,4,*start)[1]==6253
    print('one-step escape from',start,'using',r,'to',dest,'errors',e,0)
    verts,edges=component(p,*start,41)
    assert len(verts)==9 and len(edges)==8 and min(t[-1] for t in edges)==2
    path=[start,(19,115),(19,11),(71,11),(71,42899942735110929167)]
    assert [state(p,52,*b)[2] for b in path]==[2,42,4,5,1]
    print('one-label peak certified',42)

if __name__=='__main__':
    closed()
    controls()
