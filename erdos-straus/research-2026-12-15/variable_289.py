"""Additional p-dependent ordinary endpoints. Test after fixed pairs."""
from forced_289 import *
from mordell_289 import R,ok,negative,S,W as shifted
from least43gap import check
from families import _crt

@lru_cache(None)
def labels(G):
    return [f for f in div(G) if f%4==3]

@lru_cache(None)
def sums(n):
    return [x+n//x for x in div(n) if x*x<=n and gcd(x,n//x)==1]

def formula(p,G):
    for f in labels(G):
        n=gcd((p+f)//4,G//4)
        z=(p+f)//(4*n)
        for h in div(n*n):
            if (4*h*z+1)%f==0:return 'N',f,n,h,1
            if (4*h*z*z+1)%f==0:return 'N',f,n,h,2
    inv=pow(p,-1,G)
    for n in div(G//4):
        Q=-inv%(4*n)
        if Q>n+1:continue
        for a in sums(n):
            if a%Q==0:
                x=next(x for x in div(n) if (x+n//x)%Q==0)
                return 'M',Q,n,x*x,1

def verify(p,G,F):
    side,u,n,h,i=F
    assert (G//4)%n==0 and n*n%h==0 and (side=='M' or G%u==0)
    for a in (p,p+G):
        W=(a+u if side=='N' else a*u+1)//4
        assert W%n==0
        H=h*(W//n)**i
        v,m=divmod(4*H+1,u)
        assert m==0
        check(a,*((u,v) if side=='N' else (v,u)))

def variable(G,A):
    found={}
    for p in A:
        F=formula(p,G)
        if F:
            verify(p,G,F)
            found[p]=F
    return found,[p for p in A if p not in found]

def bad(p,G):
    for r in factorint(G):
        if r<7:continue
        if (p+71)%r==0 or (71*p+1)%r==0:return '71'
        if (p+23)%r==0 and r%23 not in (1,p%23):return '23'
        if any(shifted(p,q,s)%r==0 and negative(r,q) for s,q,_ in S+[('N',31,20),('N',15,2),('M',15,2),('N',47,84)]):return 'sign'
    return 'left'

if __name__=='__main__':
    G,A=cosets()
    R=[_crt(p,G,3,29) for p in A if p%71==17 and p%19==17]
    H,V=cover(29*G,R)
    T,W=variable(29*G,V)
    print('r2 after fixed',len(V),'variable',Counter(T.values()),'left',[(p%11,p%13,p%17) for p in W],flush=True)
    F,U=cover(G,A)
    T,W=variable(G,U)
    print('base survivors',len(U),'variable',len(T),'left',len(W),Counter((p%71,p%23) for p in W),flush=True)
    print('top',Counter(T.values()).most_common(10),flush=True)
    B=lift551(G,A)
    added,left=cover(G*29,[p for p in B if p%G not in F])
    X,Y=variable(G*29,[p for p in left if p%G not in T])
    print('N551 fixed survivors',len(left),'base variable',len(left)-len(X)-len(Y),'extra variable',len(X),'left',len(Y),flush=True)
    print('remaining by p mod23 and mod13',sorted(Counter((p%23,p%13) for p in Y).items()))

    for name,M,rows in [('17',29*G,Y),('46',G,[p for p in W if p%71==46])]:
        print('sparse filter',name,Counter(bad(p,M) for p in rows))
        print('remaining',Counter((p%23,p%11) for p in rows if bad(p,M)=='left'))
        print('14 mod23 by mod13',Counter(p%13 for p in rows if p%23==14 and bad(p,M)=='left'))
