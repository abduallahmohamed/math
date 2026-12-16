"""Falsify two proposed orientation rules. Run with assertions enabled."""
from math import gcd
from closure_check import cert, divs, ff
from monotone_seed import check, info, step, targets

def evaluate(p, f, q):
    X, _, H, e, _ = info(p, f, q)
    W, _, _, e2, _ = info(p, q, f)
    P = (p*p + p*(f+q) + 1)//4
    assert P == 4*X*W-H
    g, h = gcd(H,X*X), gcd(H,W*W)
    mixed = (X*W//gcd(X,W))**2 % H == 0
    assert mixed == (g*h//gcd(g,h) == H)
    if mixed:
        assert P*P % H == 0
        T = (f+q+2)//8
        L = H//2
        assert T*T-(L+T)//2 == ((q-f)//8)**2 and (L+T)%2 == 0
    hits = [(a,b) for a,b,r in [(f,q,e),(q,f,e2)] if not r]
    for a,b in hits:
        assert mixed
        check(p,a,b)
        r=ff(H)[0]
        assert step(p,(a+4*r,b+4*r),r,1)==(a,b)
    return P*P % H == 0, mixed, hits, (H,X,W,g,h)

def first(p,S0,f0,q0):
    cert(p)
    full = targets(p)
    actual = min((f+q,f,q) for f,q in full if f%8==q%8==7)
    seen=[]
    for S in range(14,S0+1,8):
        for f in range(7,S//2+1,8):
            _,mixed,hits,data=evaluate(p,f,S-f)
            if mixed:
                seen.append((S,f,S-f,data))
                assert not hits
    assert [r[:3] for r in seen]==[(S0,f0,q0)] and actual[0]>S0
    assert evaluate(p,*actual[1:])[2]
    print('p, first mixed (S,f,q,(H,X,W,g,h)), first true (S,f,q)',p,seen,actual)
    return full

if __name__=='__main__':
    cert(433)
    assert evaluate(433,7,23)[:3]==(True,False,[])
    assert evaluate(433,15,15)[2]
    print('p=433 weak test',evaluate(433,7,23),'diagonal',check(433,15,15))
    assert (31,159) in first(1201,78,31,47)
    full=first(8761,190,55,135)
    for x in (55,135):
        assert all(x not in pair for pair in full)
        for n in ((8761+x)//4,(8761*x+1)//4):
            assert all((4*h+1)%x for h in divs(n*n))
        print('p=8761 no partner in either position',x)

def hard_branch():
    # CRT: seek H=2*37*k, p=-f mod 37, p=-q mod k.
    # Fix p=25 mod 48, p=4 at 5,7,11,13,17,19,23,29,31.
    p=5373115810827769 + 1891*6470883653554320
    R,L=(p-1)//24,(p+1)//10
    assert p==24*R+1==10*L-1 and R>43 and L>43
    for t in (p,R,L,37,109):
        cert(t)
    assert p%37==13 and p%109==88
    assert next(i for i in range(2,38) if pow(i,p//2,p)==p-1)==37
    found=[]
    tested=0
    for S in range(14,375,8):
        for f in range(7,S//2+1,8):
            tested+=1
            _,mixed,hits,data=evaluate(p,f,S-f)
            assert not hits
            if mixed:found.append((S,f,S-f,data))
    assert len(found)==1 and found[0][:3]==(374,135,239)
    H,X,W,g,h=found[0][3]
    assert (H,g,h)==(2*37*109,2*37,2*109)
    assert gcd(H,p*p-1)==2 and gcd(H,R)==1 and gcd(17,30)==1
    assert (X*X%H,W*W%H)==(5254,3488)
    print('hard p,R,L',p,R,L,'pairs',tested,'first mixed',found)
    # Separate true exit and a legal start with nonzero error.
    true=[]
    for S in range(382,575,8):
        for f in range(7,S//2+1,8):
            true.extend(evaluate(p,f,S-f)[2])
    assert true==[(119,455)]
    f,q=true[0]
    assert evaluate(p,f,q)[2]
    r=next(r for r in ff((f*q-1)//4) if info(p,f+4*r,q+4*r)[3])
    assert step(p,(f+4*r,q+4*r),r,1)==(f,q)
    print('true start,r,hit,denominators',(f+4*r,q+4*r),r,(f,q),check(p,f,q))

if __name__=='__main__':
    hard_branch()
