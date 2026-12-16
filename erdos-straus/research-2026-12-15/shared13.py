"""Pointwise tests in the eleven progressions surviving refinement by 19."""
from math import gcd,prod
from itertools import combinations_with_replacement
from functools import lru_cache
from sympy.ntheory.modular import crt
from sympy import factorint, divisors, sqrt_mod, jacobi_symbol
from dual import pairs,triple
from fixed_d_axes import rows,verify
from sys import argv
from promotion import lucas

L=4324320
base={112561:[1,17],1073521:[1,13,17],2514961:[1,13],2995441:[1,17],3956401:[1,17]}
P,Q,R=142334641,169807029841,697478334001
cert=lru_cache(None)(lucas)
def ff(n):
    f=[int(r) for r,a in factorint(n).items() for _ in range(a)]
    assert prod(f)==n
    for r in f:cert(r)
    return f

def reach(q,F):
    S={1}
    for r in F:S={u*pow(r,j,q)%q for u in S for j in (-1,0,1)}
    return S

def profiles(q,H,target,total):
    # Once one submultiset hits, so do all its extensions.
    def generate(f):
        S=reach(q,H+f)
        if S & target:return
        if prod(f)%q==total:yield tuple(f)
        assert len(f)<q
        for x in range(f[-1] if f else 2,q):
            yield from generate(f+[x])
    return sorted(generate([]))

def patterns():
    assert [t for t in range(1,123) if (572*t*t+1)%123==0]==[29,53,70,94]
    assert profiles(11,[3,13],{10},6)==[(6,)]
    for t,z in [(1,[(3,),(3,3,13),(9,13)]),(13,[(),(3,13)]),(17,[(13,)])]:
        assert profiles(19,[5,13],{18,19-t},t*pow(260,-1,19)%19)==z
        print('p mod 19',t,'alpha profiles',z)
    for a in (1,2,3,4):
        H=2*3**a*13
        z=[4*H*r%71 for r in range(1,71)
           if not (reach(71,[2,13]+[3]*a+[r]) & {70,-4*H*r%71})]
        assert len(z)=={1:26,2:18,3:4,4:0}[a]
        if a==3:assert sorted(z)==[1,3,13,39]
        print('N71, power of 3',a,'whole-cofactor possibilities',sorted(z))

    residual={1,11,24,51}
    S=reach(71,[2,13,3,3,3])
    assert {t for t in range(1,71) if -39*t%71 not in S and -t%71 not in S and -39*t*t%71 not in S}==residual
    assert [(i,j) for i,j in combinations_with_replacement(sorted(residual-{1}),2) if i*j%71 in residual]==[(11,24)]
    for a in [[],[11],[24],[51],[11,24]]:
        assert not reach(71,[2,13,3,3,3]+a)&{70,(-39*prod(a))%71}

def progression():
    # All five shifts can miss simultaneously in the whole-cofactor test.
    step=4*19*L
    for b,ts in base.items():
        for t in ts:
            p=next(x for x in range(b,step,L) if x%19==t and x%128==81)
            u=2 if p%9==7 else 1
            H={3:(1,1),7:(2,2),11:(3**u,39),15:(8,16),19:(65,5)}
            admissible(p,step,H,[2,3,3,7,11,11,19])
    for t in (1,17):
        for u in (1,3,13,39):
            p,step=map(int,crt([L,19,128,23,71,41],[3956401,t,81,1,u,1]))
            H={3:(1,1),7:(2,2),11:(3,39),15:(8,16),19:(65,5),23:(6,6),
               27:(7,7),63:(4,52),71:(702,18),115:(1,13),123:(143,1)}
            admissible(p,step,H,[2,2,3,5,10,8,2,19,23,41,71])

def admissible(p,step,H,expected):
    forms=[(step,p)]
    for q in H:
        for i,h in enumerate(H[q]):
            a,b0=((1,q),(q,1))[i]
            assert (a*p+b0)%(4*h)==a*step%(4*h*q)==0
            c=(a*p+b0)//(4*h)
            forms.append((a*step//(4*h),c))
            assert not reach(q,ff(h)+[c]) & ({q-1} if i else {q-1,(-p)%q})
    assert all(gcd(a,b)==1 for a,b in forms)
    assert all(a*y!=b*x for i,(a,b) in enumerate(forms) for x,y in forms[:i])
    assert len(forms) in (11,23)
    primes=sorted(set(ff(step)) | ({17} if len(forms)==23 else set()))
    counts=[sum(all((a*j+b)%r for a,b in forms) for j in range(r)) for r in primes]
    assert min(counts)>0 and (expected is None or counts==expected)
    print('progression',p,'mod',step,'p mod 19,71',p%19,p%71,'local counts',counts)



def shifts(p,first):
    cert(p)
    assert p%19 in base[p%L] and p%52==33
    assert next(x for x in range(2,14) if pow(x,(p-1)//2,p)==p-1)==13
    a,b=(p+19)//260,(11*p+1)//156
    assert 55*a-3*b==4 and gcd(a,b)==gcd(p*p+52,a*b)==1
    assert a%8==b%8==1 and jacobi_symbol(a,b)==jacobi_symbol(b,a)==1
    if p==Q:
        assert all(jacobi_symbol(x,y)==jacobi_symbol(y,x)==1 for x in ff(a) for y in ff(b))
    print('p',p,'alpha beta',ff(a),ff(b),'p mod 169',p%169)
    hits=[]
    for q in [3,7,11,15,19,23,27,63,71,123]:
        flags=[]
        for f in [1,2,6]:
            W=(q*p+1)//4 if f==2 else (p+q)//4
            t=(-p if f==6 else -1)%q
            ok=t in reach(q,ff(W))
            assert ok==any(d%q==t*W%q for d in divisors(W*W))
            assert ok==(next(pairs(p,q,f),None) is not None)
            if ok:flags.append(f)
        if flags:hits.append((q,flags))
        if q in (11,19) or (p==R and q==71):assert not flags
    assert hits[0][0]==first
    print('hits on tested shifts',hits)
    if p==Q:
        assert (2,41701137,1813093,509) in pairs(p,23,1)
        print('first triple',triple(p,1,(2,41701137,23)))
    if p==R:
        assert (1,119231,4416,39486197) in pairs(p,27,2)
        print('first triple',triple(p,2,(1,119231,27)))

def relax(p,d):
    h=(p+d)//52
    assert 52*h==p+d and gcd(h,d)==1
    return next(((a,b) for a in divisors(h) for b in divisors(h//a) if (p*a+b)%d==0),None)

def norm(p,c):
    n=p*p+52*c*c
    F=ff(n)
    assert gcd(p,52*c)==1 and all(r%52 in {pow(7,i,52) for i in range(12)} for r in F)
    ds=divisors(n)
    cand=[int(x) for x in ds if x%52==19]
    hits=[d for d in cand if (p+d)%(52*c)==0]
    for d in hits:
        assert (p+n//d)%(52*c)==0 and relax(p,d)
        triple(p,7,(c,13,d))
    return F,len({x%52 for x in ds}),cand,hits

def transfer(p):
    f,l,ds,hs=norm(p,1)
    print('C=1',f,'support',l,'hits',hs)
    assert l=={P:11,Q:11,R:6}[p] and bool(hs)==(p==Q)
    if p==R:
        assert all(x%4==1 for x in f)
        c=next(i for i in range(1,39) if norm(p,i)[3])
        assert c==38 and 828852199 in norm(p,c)[3]
        assert relax(p,123)==(439,2777603)
        assert not sqrt_mod(-13,123,all_roots=True)
        print('first C',c,'triple',triple(p,7,(c,13,828852199)))
        print('D multiple of 13',triple(p,5,(439,2777603,123)))
    for k in [6,7]:
        m=7**k
        roots=sqrt_mod(-p*p*pow(52,-1,m),m,all_roots=True)
        assert len(roots)==2
        c=int(min(roots))
        f,l,ds,hits=norm(p,c)
        print('power',k,'C',c,'factors',f,'candidate count',len(ds),'hits',hits)
        if k==6 and p==R:assert not ds
        if k==7:
            assert m in ds and not hits and not any(relax(p,d) for d in ds)

def multiple_three():
    assert not list(rows(P,143,2))
    p,a,s=42564394321,3803,41+572*8
    cert(p)
    assert p%L==112561 and p%19==1
    assert (p+3*s)==572*74413301 and 74413301%a==0
    assert (572*a*a+1)%(3*s)==2*s
    for p,d in [(Q,566403),(R,123)]:
        assert (d-123)%1716==0
        s=d//3
        z=(p+d)//572
        assert z%3==2 and gcd(z,d)==1 and s%3
        assert jacobi_symbol(-143,s)==1
        good=[int(a) for a in divisors(z) if (572*a*a+1)%s==0]
        assert good and good==[a for a in divisors(z) if (572*a*a+1)%d==0]
        for a in good:
            triple(p,6,(a,143,d))
        print('D=143',p,d,'A',good)

def full_scan():
    for p,n in [(Q,3),(R,1)]:
        result=set()
        for _,row in rows(p,143,2):
            verify(p,2,row)
            q,a,b,c,_=row
            result.add((q,572*a*c-p,572*b*c-p))
        assert len(result)==n and any(d%3==0 and len(ff(d//3))==1 for row in result for d in row[1:])
        print('all D=143 rows, q,d,e',p,sorted(result))

if __name__=='__main__':
    if '--full' in argv:full_scan()
    multiple_three()
    patterns()
    progression()
    for p,t in [(P,3),(Q,23),(R,27)]:
        shifts(p,t)
        transfer(p)
