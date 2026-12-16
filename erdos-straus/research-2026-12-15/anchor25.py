"""Exact controls for 2p+25=39R on the 22 remaining progressions. Run with assertions."""
from math import gcd
from pathlib import Path
from sympy import divisors
from closure_check import cert, divs, ff, five, witness
from quotient_fifths import twentyfive
from shared13 import reach
from dual import pairs

M=410810400
starts=sorted(int(x)+j*82162080 for x in Path('paired_starts.txt').read_text().split()
              for j in range(5) if (int(x)+j*82162080)%25 in (1,16))
def enum(L):
 for w in range(7,L+1):
    for u in divisors(w):
        v=w//u
        if v%2==0 or gcd(u,v)!=1:continue
        for k in range(1,4*w//25+1,2):
            N=4*w-25*k
            if N<=0:continue
            for i in divisors(N):
                j=N//i
                g,r=divmod(2*v+j,k)
                h,t=divmod(2*u+i,k)
                if r or t:continue
                b=g*u;d=h*v
                if gcd(b,d)>1 or d%4!=3 or d<23:continue
                if g!=gcd(b,2*d-25) or h!=gcd(d,2*b-25):continue
                H=gcd(4*b*d,M)
                A=[p for p in starts if (p+b+d-3*b*d)%H==0]
                if A:yield w,b,d,g,h,u,v,k,i,j,len(A),A

def exclusion():
    assert len(set(starts))==22 and 2*M%(39*200)==0
    for p in starts:
        R,r=divmod(2*p+25,39)
        assert not r and R>270000 and R%200 in (13,93)
        assert R%64==13 and 2*M%(39*64)==0
        assert p%840==1 and p%11==9 and p%13==7
    small=[(j,c) for j in range(1,15) for c in range(1,14//j+1)
           if any((j*R+2*c)%25==0 for R in (13,93))]
    assert small==[(1,6),(2,7),(11,1)]
    print('j,C after mod 25',small)
    # Independent enumeration before the mod 25 sieve. The two positive
    # slopes m=8aCD-39 and s=8jCD-975 obey m*s<38025.
    count=0
    allowed=[]
    for m in range(1,38025,8):
        for s in range(1,38025//m+1,8):
            if m*s>=38025: continue
            for W in divisors(gcd((m+39)//8,(s+975)//8)):
                a,j=(m+39)//(8*W),(s+975)//(8*W)
                for C in divisors(W):
                    D=W//C
                    if D<13: continue
                    count+=1
                    R,r=divmod(m*(625+16*C*W)+25*s+48750,38025-m*s)
                    if r or R<=270000 or R%200 not in (13,93):continue
                    allowed.append((R,a,j,C,D))
    assert count and not allowed
    print('positive slope candidates',count,'survive',allowed)

def exclude_label():
 for small in (True,False):
    limit=578750 if small else 3704
    counts=[0]*5
    candidates=[]
    for s in range(3,limit//3+1,4):
      for x in range(3,limit//s+1,4):
        counts[0]+=1
        n=s*x
        V=950625 if small else (78+s)**2
        W=n+78*x-975 if small else s+78-975*x
        if not W:
            assert V%n
            continue
        u=5+16*((V//n+11)//16)
        L=n*u-V
        assert 0<L<=16*n
        cap=(1251 if small else 9)*W**2//(270000*n)
        for L in range(L,cap+1,16*n):
            u=(L+V)//n
            counts[1]+=1
            prod,r=divmod(W**2,L)
            if r:continue
            counts[2]+=1
            y,r=divmod(prod+1,x)
            if r or y%4!=3 or y<3:continue
            counts[3]+=1
            e,Q=(x,y) if small else (y,x)
            R,r=divmod(4*e+625*Q-100,s)
            if r or R<=270000 or R%200 not in (13,93):continue
            counts[4]+=1
            assert (e*Q-1)*(u*R-625)==(39*R+2*e-25)**2
            candidates.append(R)
            assert R%64!=13
    print('split by', 'e' if small else 'Q',counts,'R before mod 64',candidates)
    assert sorted(candidates)==([577493,2986693,3946213] if small else [])

def check(p):
    assert p%M in starts
    five(p)
    print('p',p,'T factors',sorted(ff(2*p+25)))

def hit(p,b):
    cap=(p+b)//(3*b-1)
    t=-p%(4*b)
    if t>cap:return []
    if t+4*b>cap:return [t] if (p+b)%t==0 else []
    return [d for d in divs(p+b) if (p+d)%(4*b)==0]

def control(p,b,d):
    assert d in hit(p,b)
    row,_=witness(p,1,b,d,2)
    print('b,d,Q',b,d,row[-1])

def smooth(P,L):
    X=[1]
    for r in sorted(set(P)):
        V=X
        while V:
            V=[u*r for u in V if u*r<=L]
            X=X+V
    return sorted(X)

def audit(p,X,n,hits=()):
    X=sorted(set(b for b in X if b<=(p+3)//8))
    H=[(b,d) for b in X for d in hit(p,b)]
    print('b tested',len(X),'hits',H)
    assert len(X)==n and H==list(hits)
    for b,d in H:control(p,b,d)

def examples():
    p=2209982767441
    check(p)
    R=(2*p+25)//39
    cert(R)
    control(p,1,2999)
    for p,b,d in [(213436601549964241,39,20507),(223090489458589201,16,10709551),
                  (228107069090653201,18,4007)]:
        check(p)
        cert((2*p+25)//39)
        assert b in smooth([2,3,13],b)
        control(p,b,d)
    E=list(enum(9))
    assert [x[:5] for x in E]==[(9,29,27,29,3)]
    print('survivors through uv=9',E)
    p=358927680103441
    check(p)
    control(p,29,27)
    assert gcd(29,2*p+25)==29 and gcd(27,2*p+25)==3
    p=4456020161041
    check(p)
    T=2*p+25
    audit(p,divs(104*T),106)
    audit(p,(b*d for b in smooth([2],(p+3)//8) for d in divs(T)),438)
    ds=[d for d in divs(T) if d%4==3]
    assert not any((p+b)%d==0 for d in ds for b in divs((p+d)//4))
    print('d divisors without a unit row',len(ds))
    control(p,18,47)
    p=34327467485463601
    check(p)
    assert not twentyfive(p)
    L=(p+3)//8
    X=smooth([2,3,13],L)
    audit(p,X,4741)
    audit(p,(b*d for b in X for d in divs(17*109*8119810093)),14758)
    audit(p,smooth(ff(4*p+50),L),41628,[(7803,22077683)])
    control(p,2604149,459)
    p=13001223387601
    check(p)
    qs=[q for q in divs(2*p+25) if q%4==3]
    for q in qs:
        for f in (1,2,6):
            W=(p*q+1)//4 if f==2 else (p+q)//4
            assert (-p if f==6 else -1)%q not in reach(q,ff(W))
            assert next(pairs(p,q,f),None) is None
    print('ordinary shifts dividing T without a hit',qs)
    control(p,9,215)

if __name__=='__main__':
    exclusion()
    exclude_label()
    examples()
