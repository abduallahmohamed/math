"""Unconditional admissibility checks. Actual simultaneous primes require Dickson."""
from forced_289 import cover,cosets,div,prod,gcd
from mordell_289 import R,ok
from sympy.ntheory.modular import crt
from sympy import factorint
from shared13 import cert
from least43gap import check,info,step
from itertools import combinations
def solve(b,z):
    special=(b,z)==(17,5)
    x=7 if special else (65 if b==17 else 45)
    y={7:185,65:429,45:141}[x]
    u=1000081
    v={7:310771,65:304217,45:301993}[x]
    for l in (u,v):cert(l)
    assert (u%71,v%551)==(46,x)
    c={16:1,27:1,25:9,49:2,121:(9 if special else 3 if z==5 else 4),
       13:12 if (b,z)==(46,5) else 9,17:16,19:17 if special else 1,23:z,29:3 if special else 1,31:1,47:1,71**2:b,167:1}
    a,m=map(int,crt(c,c.values()))
    G,A=cosets()
    assert a%G in A and all(a%r in R['extraMiss'][str(r)] and ok(a,r) for r in (31,47))
    assert not cover(29*G,[a%(29*G)])[0]
    # Force u exactly once in M71 and v exactly five times in the 551 target.
    d,e=(1,551) if b==17 else (551,1)
    a,L=map(int,crt([m**3,u**2,v**6],[a,(u-1)*pow(71,-1,u**2),(v**5-e)*pow(d,-1,v**6)]))
    K=prod(factorint(m))*u*v
    assert all(K%p==0 for p in (2,3,5,7,11,13,17,19,23))
    forms={}
    def add(name,k,j):
        h=gcd(k*a+j,K**10)
        assert (k*L)%(K*h)==0 and gcd((k*a+j)//h,K)==1,(name,h)
        forms[name]=k,j,h
        return h,(k*a+j)//h
    assert add('p',1,0)[0]==1
    for q in (3,7,11,15,23,31,47,71,167,551):
        for s in 'NM':
            k,j=(1,q) if s=='N' else (q,1)
            h,w=add(s+str(q),k,j)
            assert h%4==0
            D=h//4
            if q==71:
                assert (D,w%71)==((90,46 if b==17 else 66) if s=='N' else (90*u,46))
            if q==551 and (k,j)==(d,e):
                assert D==(14910 if b==17 else 2130)*v**5 and w%551==y
                assert (v**5*w)%551=={7:2,65:455,45:430}[x]
            if q==167 and s==('M' if b==17 else 'N'):
                assert (D,w%167)==(426,113)
            assert all((4*t*pow(w,i,q)+1)%q for t in div(D*D) for i in range(3)),(b,z,s,q,D,w%q)
    for n in (1,3):
        h,w=add('c'+str(n),2,n)
        assert all((t*Y+a)%(8*n) for t in div(h) for Y in (1,w)),(n,h)
    assert len(forms)==23
    assert all(k*m!=j*l for (k,j,_),(l,m,_) in combinations(forms.values(),2))
    # A different analytic exit works on the whole chosen progression.
    for p in (a,a+L):
        if special:
            assert p%16008==12241
            t=(p+87)//184
            f,Q=87,(92*t*t+1)//87
        elif z==14:
            j,rem=divmod(p-5833,175812)
            assert not rem
            f,Q=147,23+676*j
        else:
            j,rem=divmod(p-509897,1168376)
            assert not rem
            f,Q=1207,7+16*j
        check(p,f,Q)
    print('alternative label',f)
    print('classes',b,z,'mod11',a%11,'mod19',a%19,'mod29',a%29,'forced factors',u,v,'residual Z',y)
    print('numerator contents',[(k,v) for k,(_,_,v) in forms.items()])
if __name__=='__main__':
    for p in (12241,8929):
        cert(p)
        t=(p+87)//184
        Q=(92*t*t+1)//87
        state=179,Q+92
        assert info(p,*state)[3]>0 and step(p,state,23,1)==(87,Q)
        print('strict example',p,state,info(p,*state)[3],(87,Q),check(p,87,Q))
    for b in (17,46):
        for z in (5,14):solve(b,z)
