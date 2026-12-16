"""Exact terminal, signed orbit, threshold and legal-move checks."""
from math import gcd,isqrt
from promotion import lucas
from monotone_seed import info,step,check
from sympy.ntheory.modular import solve_congruence

def orbit(h,u,v,i):
    for _ in range(abs(i)):
        if i>0:u,v=v,(2*h-2)*v-3-u
        else:u,v=(2*h-2)*u-3-v,u
    assert (u+v+2)*(u+v+1)==2*h*u*v
    return u,v

def period(h,u,v,L):
    a,b=u,v
    n=0
    while True:
        yield n,a,b
        a,b=b,((2*h-2)*b-3-a)%L
        n+=1
        if (a,b)==(u,v):return

def parameters(i):
    u,v=orbit(5,1,2,i)
    assert u%2==v%2==0 and gcd(u,v)==2
    Q=(u+v)//2
    assert Q%52==19 and Q%5==2
    T=(Q+1)*(2*Q+1)//5
    assert T==u*v
    return Q,T,u//2,v//2

def threshold(i,base,L,jmax,want):
    Q,T,x,y=parameters(i)
    g=gcd(L,T)
    c0=(((base-2*Q-3)//g)*pow(T//g,-1,L//g))%(L//g)
    P=2*Q+3+c0*T
    step0=T*(L//g)
    assert P%L==base and c0>0
    for j in range(jmax):
        p=P+step0*j
        assert any(pow(p,r//2,r)!=1 for r in (7,11,19,23,31)) or pow(2,p-1,p)!=1
    p=P+step0*jmax
    assert p==want
    lucas(p)
    assert next(d for d in range(3,40,4) if pow(d,p//2,p)==p-1)==39
    assert p%L==base
    if x%13:x,y=y,x
    assert x%13==0 and y%13!=0
    M=(p*Q+1)//4
    G=gcd(M,(p-1)*(p-2)//4)
    assert G==x*y and M==x*y*(5+(c0+jmax*(L//g))*Q)
    H=M*x//y
    f=(4*H+1)//Q
    assert f%52==11 and info(p,f,Q)[2]==H
    assert step(p,(f+52,Q+52),13,1)==(f,Q)
    print('index, Q, c0, step of c, first j',i,Q,c0,L//g,jmax)
    print('prime, f, exact denominators',p,f,check(p,f,Q))

if __name__=='__main__':
    terminals=[]
    for m in (1,2,3):
        for h in range(1,7):
            for u in (1,2,3):
                for v in range(u,isqrt((u+m)*(u+2*m))+1):
                    if (u+v)%m or gcd(u,v,m)!=gcd(2,m):continue
                    if (u+v+2*m)*(u+v+m)==2*h*m*m*u*v:
                        terminals.append((m,h,u,v))
    assert terminals==[(1,3,3,4),(1,5,1,2),(1,6,1,1)]
    for m,h,u,v in terminals:
        S=list(period(h,u,v,104))
        ids=[n for n,a,b in S if not a%2 and not b%2 and (a+b)%104==38]
        print('m,h,u,v,period,indices',m,h,u,v,len(S),ids)
        assert ids==([9] if h==5 else [])
        if h==5:assert len(S)==28
    # Track Q+1 modulo L and (2Q+1)/5 modulo L, including negative indices.
    L=1441440
    # Sufficient smaller period used to test local valuations.
    S=list(period(5,1,2,2*32*9*25*7*11*13*61))
    assert len(S)%420==0
    for i,u,v in S:
        if i%28!=9:continue
        Q=(u+v)//2
        assert Q%52==19 and Q%5==2 and Q%16==7
        t=(Q+1)*(2*Q+1)//5
        # L has only one factor 5, hence 25 suffices.
        ok=(1238161-2*Q-3)%gcd(t,L)==0
        assert ok==(i%420 in (149,233,401))
        if ok: assert Q%61==60 and gcd(t,L)==312
    print('period, compatible indices mod 420',len(S),[149,233,401])
    assert parameters(-19)[1]>8202223197091835641
    assert min(parameters(-187)[1],parameters(149)[1])>73491897785893743342833275483427810161
    threshold(9,1081,1560,149,8202223197091835641)
    threshold(-19,1238161,L,111,73491897785893743342833275483427810161)
    # Check compatibility with the 33-form prescription from four_lists.py.
    from sympy import primerange
    Q,T,x,y=parameters(-19)
    s=list(primerange(2,64))+[167]
    a,b=map(int,solve_congruence(*[({2:17,3:4,13:2}.get(r,1),r**12) for r in s]))
    assert gcd(T,b)==19032 and (a-2*Q-3)%19032==0
    assert all(T%r for r in primerange(67,128))
    print('compatible refinement of 33-form progression')
