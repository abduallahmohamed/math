"""Certificate of a delayed transfer, the large-factor cutoff and its scope."""
from math import gcd
from anchor25 import cert,divs,ff,witness
from shared13 import reach
from dual import pairs,triple
from sympy import jacobi_symbol,primerange

def starts(p,q):
    cert(p);cert(q)
    assert p%4==1 and q%4==3 and p>q
    return tuple(f for f in (1,2,6) if next(pairs(p,q,f),None))

def controls():
    for p,q,r,T in [(97,23,5,6),(821209,19,205307,1)]:
        cert(r)
        assert 4*r*T==p+q and not ({1,6}&set(starts(p,q)))
        Q=pow(q,-1,4*r)
        good=Q-1 in reach(Q,ff((p*Q+1)//4))
        assert good==(p==97)
        if good:
            assert Q==7 and triple(p,2,(1,34,Q))==(25,850,16490)
        else:
            assert r>2*q*q*T*T and 7*r>q**3*T*T and T==1
        print('control',p,'q r T',q,r,T,'first linked Q',Q,'F2',good)
    q,r,T=59,494066610127,1551
    p=4*r*T-q;L=(p-1)//24
    cert(L);cert(r)
    assert 24*L+1==p and L%210==187
    assert not set(starts(p,q))&{1,6}
    assert pow(r,q//2,q)==pow(p,q//2,q)==q-1 and r>q**3*T*T
    A,c,D,Q=1,11,3,47
    assert q==Q+4*A*A*D and T==A*c*D*Q
    row,z=witness(p,A,c*r,4*A*c*r*D-1,1)
    assert row[-1]==Q and (p+Q)//4%r!=0
    print('F1 exception in C only',p,row,z)

def delayed():
    q,r,T=146539,476674221869,1
    p=4*r*T-q
    cert(r)
    assert not starts(p,q) and p%24==1
    assert pow(r,q//2,q)==q-1 and pow(p,q//2,q)==q-1
    assert 10*q*q*T*T<r and 7*r<q**3*T*T
    Q0=pow(q,-1,4*r)
    t0=(q*Q0-1)//(4*r)
    assert t0==110443 and Q0==1437032628471
    target=532
    Q=Q0+4*r*target
    t=t0+q*target
    limit=(q*T*T-1+q*t)//r
    assert limit==24
    candidates=[]
    for h in range(1,limit+1):
        k=(h*r-q*t0)%(q*q)
        if 1<=k<q*T*T:
            candidates.append((h,k,(h*r-k-q*t0)//(q*q)))
    assert candidates==[(24,144907,532)]
    print('delayed p q r',p,q,r,'Q0 t0',Q0,t0,'modular checks',limit,'survive',candidates)
    h,k,index=candidates[0]
    assert (q*T*T-1)//k==1
    s=1
    w=(q*T*T-s*k)//h
    assert w==68 and w*h+s*k==q*T*T
    solutions=[]
    for C in divs(w):
        if w%(C*C):continue
        D=w//(C*C)
        ell,rem=divmod(s+q*T,C*D)
        b,rem2=divmod(k+T,C*D)
        assert rem==rem2==0 and 4*C*t==ell+q*b
        A,rem=divmod(ell*r+C,q)
        assert not rem and h==4*T*t-b*ell*D and r*h==k+q*t
        assert q*h+4*s*t==ell*ell*D
        row,z=witness(p,A,C,4*A*C*D-p,2)
        assert row==(2,A,b*r,C,D,Q)
        solutions.append(z)
        print('solution',row,'denominators',z)
    assert len(solutions)==2 and solutions[0]==solutions[1]
    # Independent check via full signed residues of every transported M.
    for i in range(target+1):
        U=Q0+4*r*i
        V,rem=divmod(p*U+1,4*r)
        assert not rem and V==T*U-(t0+i*q)
        assert (U-1 in reach(U,[r]+ff(V)))==(i==target)
    print('first F2 hit at 1-based index',target+1,'Q',Q)

def four_pairs():
    # Only the first negative prime shift for each of the previous four inputs.
    hits=0
    for L in [224686690037,3192840757,283312173877,109390705663037]:
        cert(L);p=24*L+1
        q=next(x for x in primerange(3,100) if x%4==3 and pow(p,x//2,x)==x-1)
        print('input',p,'q',q,'original hits',starts(p,q))
        for src,W in [('N',(p+q)//4),('M',(q*p+1)//4)]:
            for r in sorted(set(ff(W))):
                if pow(r,q//2,q)!=q-1:continue
                Q=pow(q,-1,4*r)
                assert Q%4==3 and jacobi_symbol(r,Q)==-1
                target=(p*Q+1)//4 if src=='N' else (p+Q)//4
                assert target%r==0
                R=reach(Q,ff(target))
                ok=Q-1 in R or (src=='M' and -p%Q in R)
                assert ok==any(next(pairs(p,Q,f),None) for f in ((2,) if src=='N' else (1,6)))
                print(src,'r Q transported hit',r,Q,ok)
                hits+=int(ok)
    assert hits==4

def alternate():
    for p,q in ((821209,19),(1906696740937,146539),(3065189249227849,59)):
        a=(-p)%(4*q);b=pow(a,-1,4*q)
        assert a%4==b%4==3 and pow(p,q//2,q)==q-1
        assert (p+a)%(4*q)==(p*b+1)%(4*q)==0
        hits=[(x,f) for x in (a,b) for f in (1,2,6) if next(pairs(p,x,f),None)]
        assert bool(hits)==(p==821209)
        print('swap factor to q',p,q,a,b,hits)

if __name__=='__main__':
    controls()
    delayed()
    four_pairs()
    alternate()
