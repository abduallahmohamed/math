"""Restricted retention and the prime coset certificate. Run with assertions."""
from collections import Counter,defaultdict
from math import gcd
from sympy import divisors, factorint, totient, isprime, n_order
from retained_prime import nu,cert,check,targets,divs,info

def opposite(p,q):
    r=nu(p)
    m=(p*q+1)//4
    L=q if m%r==0 else r*q
    assert gcd(m,L)==1
    R=defaultdict(list)
    for d in divs(m):
        R[d%L].append(d)
    direct=set()
    for v in list(R):
        for d in R[v]:
            for e in R.get(-v%L,()):
                a,b=d//gcd(d,e),e//gcd(d,e)
                s=m//(a*b); k=(a+b)//q
                assert s*a*b==m and k*q==a+b
                if a>b:continue
                f,rem=divmod(4*s*a*a+1,q)
                assert not rem and f<p
                x,y,z=check(p,f,q)
                assert (x,y,z)==(s*a*k,s*b*k,p*m)
                assert x*y*z%r==0
                D=min(a*b,s*a,s*b)
                assert D**3<=m*m and q<=4*D*D+1
                assert D<=2*m//L
                direct.add((f,q))
    return direct

def rank(mat,q):
    B=[r[:] for r in mat]
    i=0
    for j in range(len(B)):
        z=next((z for z in range(i,len(B)) if B[z][j]%q),None)
        if z is None:continue
        B[z],B[i]=B[i],B[z]
        for l in range(i+1,len(B)):
            a=B[l][j]*pow(B[i][j],-1,q)%q
            B[l]=[(v-a*w)%q for v,w in zip(B[l],B[i])]
        i+=1
    return i

def moment(q,h,X):
    k=len(X)
    if k<2 or k>h:return None
    assert len({pow(x,2*h,q) for x in X})==1
    b=len(X&{-x%q for x in X})//2
    size=k//2
    C=[1]+[0]*(h-1)
    for x in X:
        for i in range(1,h):
            C[i]=(C[i]+x*x*C[i-1])%q
    t=h-k+1
    assert bool(any(C[t:t+size]))==bool(b)
    if b:assert any(C[t:t+b])
    if size<=24:
        assert rank([C[t+i:t+i+size] for i in range(size)],q)==b
    return k,b,C[t:t+size]

def prime_test(p,q):
    cert(p);cert(q)
    m=(p*q+1)//4;r=nu(p)
    assert m%r==0
    D={d%q for d in divs(m)}
    print('p r Q M size',p,r,q,m,len(D))
    for e in divisors(q-1):
        if e%2 or e<4:continue
        groups=defaultdict(set)
        for x in D:groups[pow(x,e,q)].add(x)
        peak=max(map(len,groups.values()))
        if p==1672609:
            print('order, peak, half',e,peak,e//2)
            assert peak<=e//2
        for u,X in sorted(groups.items()):
            result=moment(q,e//2,X)
            if p==1672609 and e==10 and u in (1,1326,628,99):
                print('u k pairs coefficients',u,result)
    full=moment(q,(q-1)//2,{2*x%q for x in D})
    if p==49993:
        assert full[:2]==(17,2) and full[2][:2]==[0,30]
        print('normalized cancellation',full)
    pairs=opposite(p,q)
    assert pairs
    print('opposite exits',sorted(pairs))

if __name__=='__main__':
    p=1201;r=nu(p)
    for m in range(p//(4*r)+1,p//(2*r)+1):
        f=4*r*m-p
        A={x%f for x in divs(r*m)}
        G={1}
        while True:
            B={x*y%f for x in A for y in G}
            if G==B:break
            G=B
        assert 2*len(A)<len(G)<=int(totient(f))
    print('size test fails at all 27 labels',check(p,31,159))
    for p in (73,97,241,1201,2521,3049):
        r=nu(p)
        goal=set()
        qs=set()
        for f,q in targets(p):
            if f>=p:continue
            qs.add(q)
            if any(d%r==0 for d in check(p,f,q)):goal.add((f,q))
        got=set().union(*(opposite(p,q) for q in qs))
        assert got==goal
        print('p Qcount retained exits',p,len(qs),len(got))
    assert not opposite(1672609,7)
    for p,q in ((1672609,131),(1672609,2351),(49993,43)):
        prime_test(p,q)
