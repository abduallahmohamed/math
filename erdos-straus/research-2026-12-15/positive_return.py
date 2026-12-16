"""Replay smaller-parent classification, prescribed returns and the density bound."""
from array import array
from math import gcd
from closure_check import cert,divs,witness,five

def signs(p,values):
    return tuple(1 if pow(x,p//2,p)==1 else -1 for x in values)

def parents(r,s):
    n=r*s-1
    P=[(1,n-r),(n-s,1),(s-1,r-1)]
    if r==4:P.append((2*s-1,2))
    if s==4:P.append((2,2*r-1))
    return P

def geometry():
    for r in range(2,42):
        for s in range(2,42):
            n=r*s-1
            actual={(A,-r*A%n) for A in range(1,n) if A*(-r*A%n)<n}
            assert actual==set(parents(r,s))
            if n>3:assert all(4*A*C>n+1 for A,C in actual)
    print('All 1600 ordered tests of the smaller-parent list passed, including 4 and coincident endpoints.')

def check(p,r,s):
    cert(p)
    n=r*s-1
    a,t=divmod(p,n)
    assert t==r and p%24==1 and a>0 and r%4==s%4==2
    sig=signs(p,[n,r,s,a,n-r,n-s,r-1,s-1,a+1,a*s+1])
    assert sig[0]==sig[-1]==-1
    mask=0
    for i,(A,C) in enumerate(parents(r,s)):
        assert (A*p+C)%n==0
        if (p+n)%(4*A*C):continue
        mask|=1<<i
        witness(p,A,C,n,2)
        D=(p+n)//(4*A*C)
        if i==0:assert (4*D+1)%n==0
        else:
            if i==1: F,G=4*D+r*r,4*D*s*s+1
            else: F,G=4*D*(r-1)**2+r*r,4*D*(s-1)**2+1
            assert F%n==G%n==0
            u,Y,c=(r,F,4*D) if r<=s else (s,G,1 if i==1 else 4*D+1)
            assert 0<Y//n<=8*D and (Y//n+c)%u==0
    return sig,mask

def full(p,products,families):
    out=[]
    for w in products:
        for A in divs(w):
            C=w//A
            for f in families:
                for d in divs(A+p*C if f==1 else A*p+C):
                    if (d+(1 if f==1 else p))%(4*w):continue
                    witness(p,A,C,d,f)
                    out.append((A,C,d,f))
    return out

def controls():
    P=parents(6,10)
    sigs=set()
    for mask,p in enumerate([986924689,361427929,98731609,24837649,1762845961,199624441,378210361,249156121]):
        sig,hits=check(p,6,10)
        sigs.add(sig)
        assert mask==hits
        for j,(A,C) in enumerate(P):
            assert (p+59*(1 if mask>>j&1 else 4))%(A*C)==0
        got=full(p,[53,49,45],[2])
        assert got==[(A,C,59,2) for j,(A,C) in enumerate(P) if mask>>j&1]
        print('F2 all ordered splits',mask,p,got)
    for p in [57649,71809]:
        sig,mask=check(p,6,10)
        sigs.add(sig)
        got=full(p,[59,53,49,45],[1,2])
        assert got==([] if p==57649 else [(1,53,59,2)])
        print('F1 and F2 all ordered splits including n',p,got)
    assert len(sigs)==1
    print('common signs',sigs.pop())
    assert check(25321,10,6)[1]==check(67801,10,6)[1]==4
    sigs=set()
    for p,expected in [(80397554521396561,4),(119958711725605201,0)]:
        five(p)
        sig,mask=check(p,6,30)
        sigs.add(sig)
        assert mask==expected and p%82162080==4436881
        print('five misses',p,'mask',mask,'reverse multiple',witness(p,1,149,179*1485,1))
    assert len(sigs)==1
    print('common signs',sigs.pop())
    p=68555089
    cert(p)
    n=27433
    r,s=p%n,pow(p,-1,n)
    m=n-r
    R,S=p%m,pow(p,-1,m)
    a=p//n
    t=(a+1)*r//m
    b=a+1-t*(s-1)
    z=t*(s-1)//R
    assert r*s==n+1 and R*S==m+1 and signs(p,[n,m,m-R])==(-1,)*3
    labels=[n,m,r,s,R,S,n-s,m-R,m-S,a,a+1,a+t,a+t+1,t,b,z]
    indices={d:((-p%d)*(-pow(p,-1,d)%d)-1)//d for v in labels for d in divs(v) if pow(d,p//2,p)==p-1}
    assert len(indices)==16 and min(indices.values())==7
    print('relaxed adjacent test',p,labels,sorted(indices.items()))
    assert check(34640233,94,2082)[1]&4

def density():
    # Upper rounding per summand. phi for odd arguments only.
    R=1602
    phi=array('I',range(R*R))
    for l in range(3,R*R,2):
        if phi[l]==l:
            for m in range(l,R*R,2*l): phi[m]-=phi[m]//l
    scale=10**14
    upper=terms=0
    for r in range(2,R+1,4):
        for s in range(2,R+1,4):
            n=r*s-1
            if (r-1)%gcd(n,24):continue
            for w in {n-r,n-s,(r-1)*(s-1)}:
                if gcd(w,n)>1 or (n+1)%gcd(24,w):continue
                den=phi[n]*phi[w]
                upper+=(scale*phi[gcd(24,n*w)]+den-1)//den
                terms+=1
    assert 1000*upper<167*scale
    print('finite box',R,terms,'union bound <=',upper,'/',scale)
    # Exact inequalities used for the complementary tail.
    from fractions import Fraction as Q
    assert 6**10>7**9 and 8**10>Q(69,100)**10*15**9
    assert 6**10*Q(144,55)**9<31**10*Q(69,100)**20
    assert (Q(1,2)+Q(5,16))**5 < Q(47,100)**5*2**4
    assert Q(5,16)**5 < Q(86,100000)**5*R**4
    bound=Q(167,1000)+2*31*Q(47,100)*Q(86,100000)
    assert bound<Q(1,5)
    print('relative upper density strictly below',bound)

if __name__=='__main__':
    geometry()
    controls()
    density()
