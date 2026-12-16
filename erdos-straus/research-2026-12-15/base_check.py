"""Final audit of the two distinct sieves and the first successful shifts."""
from promotion import *
from sympy import isprime
from dual import pairs

def load(path):
    lines=open(path).read().splitlines()
    counts={};details=[]
    for row in lines:
        s=row.split()
        if s[0]=='q':
            key=int(s[1]),int(s[3])
            assert key not in counts
            counts[key]=int(s[s.index('valid')+1])
        else:
            assert s[0] in ('candidate','exact')
            details.append(tuple(map(int,s[1:])))
    assert len(counts)==28 and len(set(details))==len(details)
    return counts,details

def audit(suffix):
    c,A=load('one_base.'+suffix)
    d,B=load('base_verify.'+suffix)
    assert c==d
    survivors=set()
    totals=Counter();ex=[]
    for p,q,f,u,h,l in A:
        assert p%24==1 and gcd(p,q)==1 and 55<p<=10**11
        V,_,H,C=blocks(p,q,f,55,bool(u))
        assert H*l==h and trim(p,q,f)[0]==h*C
        T=goals(q,V,f)
        ans=budget(C,q,forbidden(q,H,T))
        assert ans and ans[0] in (1,2)
        if ans[0]==2:
            survivors.add((p,q,f,u))
            assert direct(p,q,f,V,H,C,2)==2
        prime=isprime(p)
        totals[u,prime,ans[0]]+=1
        if not prime:
            if ans[0]==2:
                fs=factorint(p)
                assert any(1<r<p and p%r==0 for r in fs)
            continue
        if ans[0]==2:
            lucas(p)
            assert q==51 and f==2 and h==1 and l==1
            a,b,z=ans[1:]
            assert a*b*z==V and (a+b)%q==0
            triple(p,2,(a,b,q))
            # Check an actual earlier solution with zero additional bases.
            hits=[]
            for g in (2,6):
                Y,_,J,E=blocks(p,3,g,55,bool(u))
                if direct(p,3,g,Y,J,E,0)==0:hits.append(g)
            assert hits
            if u==0:ex.append((p,q,a,b,z,hits))
    assert survivors==set(B)
    print('sieve',suffix,'valid across 28 sides',sum(c.values()))
    for u in (0,1):
        print('trim',u,'flagged, exact, prime flagged, prime exact',
              sum(n for (v,_,_),n in totals.items() if v==u),
              sum(n for (v,_,k),n in totals.items() if v==u and k==2),
              sum(n for (v,b,k),n in totals.items() if v==u and b),totals[u,True,2])
    for data in sorted(ex):print('p q ratio numerator denominator unused earlier sides',*data)
    assert len(ex)==(6 if suffix=='log' else 0)
    assert {(p,q,f) for p,q,f,u in survivors if not u}=={(p,q,f) for p,q,f,u in survivors if u}

def first():
    with open('big.check') as fp:L=[tuple(map(int,l.split())) for l in fp]
    cnt=Counter();example=None
    for p,q0 in L:
        for q in range(3,q0,4):
            assert not any(next(pairs(p,q,f),None) for f in (1,2,6))
        out=[]
        for f in (2,6):
            V,_,H,C=blocks(p,q0,f,55,False)
            if (ans:=budget(C,q0,forbidden(q0,H,goals(q0,V,f)))):
                assert direct(p,q0,f,V,H,C,ans[0])==ans[0]
                out.append((ans[0],f,H,C,ans[1:]))
        best=min(out)
        cnt[best[0]]+=1
        if best[0]==1 and example is None:example=(p,q0,best)
    print('first among selected',dict(cnt),'one-base example',example)

if __name__=='__main__':
    audit('small')
    audit('log')
    first()

def outside_range():
    # Replacing just the last prime keeps its residue at 51 and integrality of p.
    for k,expected in [(77,7),(3987,15)]:
        r=1171+306*k
        W=23**2*73**2*151*r
        p,rem=divmod(4*W-1,51)
        assert rem==0 and p%24==1 and p>10**11
        lucas(p);lucas(r)
        assert blocks(p,51,2,55,False)==(W,1,1,W)
        assert budget(W,51,{50})[0]==2 and direct(p,51,2,W,1,W,2)==2
        firsthit=None
        for q in range(3,52,4):
            for f in (1,2,6):
                if (ans:=next(pairs(p,q,f),None)):
                    a,b,c,d=ans
                    triple(p,f,(a,d,q) if f==6 else (a,b,q))
                    firsthit=(q,f,a,b,c,d)
                    break
            if firsthit:break
        assert firsthit[0]==expected
        print('outside K=55 k r p first q family parameters',k,r,p,firsthit)
if __name__=='__main__':outside_range()
