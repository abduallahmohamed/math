"""Exact controls for F2 reflection, inverse paths and a prescribed factor of Q."""
from math import gcd,isqrt
from anchor25 import check,divs,cert,witness,ff,starts,M

def reflect(p,A,B,C,D,Q,k):
    assert A+B==C*Q and 4*D*A*B==p*Q+1 and p%4==1 and Q%4==3 and Q>0
    d=4*A*C*D-p
    assert d>0 and d*Q==4*D*A*A+1
    a=k*d-A
    q=Q+4*D*k*(a-A)
    r=p+4*C*D*(a-A)
    b=C*q-a
    assert d*q==4*D*a*a+1 and q>0 and q%4==3 and r%4==1
    assert C*q-k*r==C*Q-k*p and 4*D*a*b==r*q+1
    return r,a,b,q

def descend(p,A,B,C,D,Q,k):
    s=C*Q-k*p
    assert s>=0 and p>0 and k>0
    steps=0
    while p>0:
        A,B=sorted((A,B))
        d=4*A*C*D-p
        assert 0<d<=p-2 and C<(p-d)*A
        r,a,b,q=reflect(p,A,B,C,D,Q,k)
        assert a<A and r<p and reflect(r,a,b,C,D,q,k)==(p,A,B,Q)
        p,A,B,Q=r,a,b,q
        steps+=1
    h=-min(A,B)
    v=-p-4*D*C*h
    assert h>0 and v%4==3 and v*Q==4*D*h*h+1
    assert s==4*k*C*D*h+C*Q+k*v and s>=4*k*C*D+3*(C+k)
    return h,v,Q,steps

def reverse(C,D,h,v,q,k,side,n):
    # First reflect the negative endpoint (side=0) or positive endpoint (side=1).
    # Thereafter the larger entry is the only possible way away from the seed.
    p=-4*D*C*h-v
    a,b=-h,C*q+h
    if side:a,b=b,a
    for i in range(n):
        r,A,B,Q=reflect(p,a,b,C,D,q,k)
        assert r>max(p,0) and 0<A<B
        p,a,b,q=r,B,A,Q
    return p,b,a,q

def all_paths(p,D,h,v,q):
    assert D>=2 and 4*D*h*h+1==v*q and v%4==q%4==3
    if (p+v)%(4*D):return [],[],[]
    cs=divs((p+v)//(4*D))
    seen=[]
    hits=[]
    for C in cs:
        for side in [0,1]:
            n=1
            def path(k):
                return reverse(C,D,h,v,q,k,side,n)
            while path(1)[0]<=p:
                lo,hi=1,2
                while path(hi)[0]<p:hi*=2
                while hi-lo>1:
                    mid=(lo+hi)//2
                    if path(mid)[0]<p:lo=mid
                    else:hi=mid
                k=lo if path(lo)[0]>=p else hi
                r,A,B,Q=path(k)
                assert r>=p and (k==1 or path(k-1)[0]<p)
                seen.append((C,side,n))
                if r==p:
                    assert descend(p,A,B,C,D,Q,k)==(h,v,q,n)
                    row,_=witness(p,A,C,4*A*C*D-p,2)
                    assert row==(2,A,B,C,D,Q)
                    hits.append((C,side,n,k))
                n+=1
    return list(cs),seen,hits

def benchmark(p,R,minimum):
    # R is a specified prime factor of Q, independent of the input p.
    cert(p);cert(R)
    assert R%8==5
    cap=isqrt(p//2)
    cand=set()
    for A in range(1,cap+1):
        if A%R==0:continue
        start=-pow(4*A*A,-1,R)%R
        start+=max(0,(minimum-start+R-1)//R)*R
        for D in range(start,p//(2*A)+1,R):cand.add((A,D))
    sqrt_minus_one=pow(2,(R-1)//4,R)
    assert sqrt_minus_one**2%R==R-1
    for D in range(minimum,cap+1):
        if D%R==0:continue
        z=-pow(4*D,-1,R)%R
        r=pow(z,(R+3)//8,R)
        if r*r%R!=z:r=r*sqrt_minus_one%R
        if r*r%R!=z:continue
        for a in (r,R-r):
            start=a+max(0,(cap-a)//R+1)*R
            for A in range(start,p//(2*D)+1,R):cand.add((A,D))
    rows=[]
    for A,D in sorted(cand):
        u,rem=divmod(4*A*A*D+1,R)
        assert not rem and A*D<=p//2
        for d in divs(u):
            C,r=divmod(p+d,4*A*D)
            if d%4!=3 or r:continue
            Q=R*(u//d)
            B=Q*C-A
            if B<A:continue
            row,_=witness(p,A,C,d,2)
            assert row==(2,A,B,C,D,Q)
            rows.append((A,B,C,D,Q))
    print('factor scan p,R,minimum D,candidates,rows',p,R,minimum,len(cand),rows)
    return len(cand),rows

def tests():
    assert descend(29,4,39,1,2,43,1)==(1,3,3,1)
    for C,k in [(1,1),(5,2),(11,37)]:
        p,A,B,Q=reverse(C,2,1,3,3,k,0,1)
        assert p==8*C*(3*k+1)-3 and C*Q-k*p==8*k*C+3*(C+k)
        assert descend(p,A,B,C,2,Q,k)==(1,3,3,1)
        print('sharp C,k,p,Q',C,k,p,Q)
    seed=(13,2,19,11)
    for side in (0,1):
        p,A,B,Q=reverse(5,*seed,7,side,3)
        assert (5,side,3,7) in all_paths(p,*seed)[2]
        print('constructed depth-3 control',side,p)
    good=1009047299052241
    hard=2209982767441
    for p in (good,hard):
        check(p)
        cs,seen,hits=all_paths(p,*seed)
        print('C divisors',cs,'paths through target',seen,'hits',hits)
        if p==good:
            assert (1,1,1,24286302567) in hits
            assert p==41548*24286302567-1475
        else:
            assert not hits
            print('unrestricted row',witness(p,1,1,2999,2)[0])
    assert (1,14,1,11,15) in benchmark(41,5,1)[1]
    R=(2*hard+25)//39
    assert hard%M in starts and hard%840==1 and hard%11==9 and hard%13==7
    assert benchmark(hard,R,13)==(223,[])

if __name__=='__main__':
    tests()
