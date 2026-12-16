"""Local lifting for the proposed first-label 167 counterexample, conditional on prime tuples."""
from math import gcd,prod
from itertools import product
from sympy import primerange,divisors
from sympy.ntheory.modular import crt
R=[31,51,99,119,167]
def tests(r,n,x):
 return [(h,i) for h in divisors(n*n) for i in range(3) if (4*h*pow(x,i,r)+1)%r==0]
def ok(r,n,res):
 if not gcd(r,n)==1:return False
 x=res*pow(4*n,-1,r)%r
 return tests(r,n,x)==([(6137,0)] if r==167 else [])
qs=list(primerange(2,168))
def qr(q):return sorted({i*i%q for i in range(1,q)})
def choose():
 # 17 and 19 prescribed. Avoid affecting the five rows elsewhere.
 for t in product(range(1,65,8),[1,4,7],[1,4],qr(7),qr(11)):
    z={2:t[0],3:t[1],5:t[2],7:t[3],11:t[4],17:3,19:4}
    ns={r:prod(q for q in z if q!=2 and (z[q]+r)%q==0)*(((z[2]+r)&-(z[2]+r))//4) for r in R}
    if any((z[2]+r)%64==0 or (z[3]+r)%9==0 for r in R):continue
    if not ok(51,ns[51],37):continue
    p119=next(i for i in range(3,119,17) if i%7==z[7])
    if not ok(119,ns[119],p119):continue
    p99=next(i for i in range(z[3],99,9) if i%11==z[11])
    if not ok(99,ns[99],p99):continue
    for q in (31,167):
        choice=[i for i in qr(q) if ok(q,ns[q],i) and all((i+r)%q for r in R)]
        if not choice:break
        z[q]=choice[0]
    else:
        print(z,ns,flush=True)
        return z
def build():
 z=choose()
 mods=[];res=[]
 for q in qs:
    n={2:64,3:9}.get(q,q)
    base=z[q] if q in z else next(i for i in qr(q) if all((i+r)%q for r in R))
    while True:
        extra=[r for r in range(3,168,4) if (base+r)%n==0]
        if not extra:break
        # Keep valuations exactly if possible, especially on R
        k=min(range(q),key=lambda k:sum((100 if r in R else 1) for r in extra if (base+k*n+r)%(q*n)==0))
        base+=k*n
        n*=q
    mods.append(n)
    res.append(base)
 a,L=map(int,crt(mods,res))
 print('CRT',a,L)
 return a,L

def verify(a,L):
    assert a%7752==7585 and L%7752==0 and gcd(a,L)==1
    assert all(L%r==0 for r in range(3,168,4))
    count=1
    for r in range(3,168,4):
        n=gcd((a+r)//4,L//4)
        u=(a+r)//(4*n)
        v=L//(4*n)
        assert v%r==0 and gcd(u,L)==1
        hits=tests(r,n,u%r)
        print(r,n,u%r,hits)
        assert hits==([(6137,0)] if r==167 else [])
        count+=1
    assert count==43 and all(L%q==0 for q in primerange(2,count+1))
    assert n==1938 and u%19 and v%19==0
if __name__=='__main__':verify(*build())

def double():
    from itertools import combinations
    from least43gap import analyze
    from signed_arc43 import step,info,check
    x,m=build()
    a,L=x+m,5*m
    print('double CRT',a,L)
    assert a%7752==7585 and L%7752==0
    assert L%2346204==0 and a%2346204==1833589
    forms=[(a,L)]
    for dual in (False,True):
        for r in range(3,168,4):
            b,c=(r,1) if dual else (1,r)
            n=gcd((a*b+c)//4,L*b//4)
            u=(a*b+c)//(4*n)
            v=L*b//(4*n)
            assert v%r==0 and gcd(u,L)==1
            assert 4*n*u==a*b+c and 4*n*v==L*b
            forms.append((u,v))
            hits=tests(r,n,u%r)
            want=[]
            if not dual and r==167:
                assert n==1938 and u%19 and v%19==0
                want=[(6137,0)]
            if dual and r==147:
                assert n==155363 and n*n==6137*3933137
                want=[(6137,0),(3933137,2)]
            assert hits==want
            if hits: print('M' if dual else 'N',r,n,hits)
    assert len(forms)==85 and all(u*v0!=u0*v for (u,v),(u0,v0) in combinations(forms,2))
    assert all(L%q==0 for q in primerange(2,len(forms)+1))
    assert all(gcd(u,L)==gcd(u,v)==1 for u,v in forms)
    for p in [a,a+L]:
        assert analyze(p,167,147)[:5]==(17,p//68+1,31,67,2)
        R=(p+371)//6324
        assert R*6324==p+371 and (527*p+3)%371==0
        H=527**2*R
        Q=(4*H+1)//371
        assert Q*371==4*H+1 and 371<4*R
        N,M,h,e,_=info(p,439,Q+68)
        assert 527*439*N-3*371*h==-4373369 and h>4373369**2 and e
        assert step(p,(439,Q+68),17,1)==(371,Q)
        check(p,371,Q)
    print('85 primitive forms. Guaranteed position zero at 371.')
if __name__=='__main__':double()
