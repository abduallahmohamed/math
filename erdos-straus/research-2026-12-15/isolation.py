"""Check isolation of the paired nonsquares on one prime. No conjectural assumptions."""
from math import gcd,isqrt,prod
from sys import argv
from subprocess import check_output
from shared13 import ff,cert,reach,pairs,triple,base,L
from reuse143 import five
from d143 import factors64,ds
from dual import dual
from sympy import divisors

P=550179982801
K=262144
data=[(11,39,38794742377),(63,52,166641052483)]
def second(p,m,T,r):
    for v in range(T//m+1,(2*T-1)//m+1):
        for l in divisors(v):
            for c in divisors(v//l):
                D=v//(l*c)
                a=m*c+l*r
                d=4*a*c*D-p
                b,u=divmod(p*a+c,d)
                if u or b<a or b%r or (a+b)%c:continue
                q=(a+b)//c
                assert dual(p,a,b,c,D)[:2]==(q,d)
                s=m*l*c*D-T
                k=m*(b//r)*c*D-T
                assert 0<4*s<m and s*k<T*T and l*c*D==T//m+1
                yield q,a,b,c,D

def controls():
    from all_axes import scan
    from sympy import primerange
    counts=[0,0]
    for p in [n for n in primerange(5,500) if n%4==1]+[2081]:
        rows=scan(p)
        for m in (3,7,11,15,19,63):
            for r in set(ff((m*p+1)//4)):
                T=(m*p+1)//(4*r)
                if r<=4*T*T+1 or next(pairs(p,m,2),None):continue
                assert m<4*r
                direct={f:[row for row in rows[f] if prod(row[1:])%r==0] for f in (1,2)}
                ds0=[d for d in divisors(T) if (p+d)%(4*m)==0]
                extra=list(second(p,m,T,r))
                assert not direct[1] and bool(direct[2])==bool(ds0 or extra)
                assert all(row in direct[2] for row in extra)
                for d in ds0:
                    b=4*T*r//d
                    row=(b+m,m,b,1,(p+d)//(4*m))
                    assert row in direct[2]
                    triple(p,2,(m,b,b+m))
                counts[bool(ds0 or extra)]+=1
    assert min(counts)>0
    print('dominant prime controls, excluded and reused',*counts)
    p,m,T,r=5892197,75,218,506783
    cert(p);cert(r)
    assert m*p+1==4*T*r and r>4*T*T+1 and p%4==1
    assert next(pairs(p,m,2),None) is None and m-1 not in reach(m,ff(T)+[r])
    assert all((p+d)%(4*m) for d in divisors(T))
    extra=list(second(p,m,T,r))
    assert (16217131,506858,31*r,1,3) in extra
    print('second test required',p,extra)

def classify():
    # Every signed product on t is in the displayed support. Check all
    # possible singletons and pairs, plus the triple rule on units of charge 1.
    coords={(pow(2,a,9),pow(3,b,7)):(a,(b-2*a)%6) for a in range(6) for b in range(6)}
    units={x:coords[x%9,x%7] for x in range(1,63) if gcd(x,63)==1}
    assert len(units)==36 and [units[x] for x in (2,13,10,62)]==[(1,0),(2,5),(0,1),(3,3)]
    assert {(a,c) for x,(a,c) in units.items() if 62 not in reach(63,[2,2,13,x]) and c in (2,3,4)}=={(2,2),(0,3),(4,4)}
    for x,(a,c) in units.items():
        for y,(b,f) in units.items():
            if c in (2,3,4) and 62 not in reach(63,[2,2,13,x,y]):assert b==4*f%6
    ones=[x for x in units if units[x][1]==1]
    for x in ones:
        for y in ones:
            for z in ones:
                if 62 in reach(63,[2,2,13,x,y,z]):continue
                assert units[x]==units[y]==units[z]==(4,1)
    allowed={x for x,(a,c) in units.items() if c in (0,1)}
    assert all((pow(x,3,7)==1)==(c==0) for x,(a,c) in units.items() if x in allowed)
    for b in base:
        assert b%32==17 and (63*b+1)%208==0 and (63*b+1)//208%63==10
        assert gcd((63*b+1)//208,2*3*5*7*11)==1
    for q in (3,7,11,15,19,71):
        for n in ([63*q-1,abs(q-63)] if q!=71 else [63*q-1]):
            assert not any(r%63 in allowed and r not in (2,3,5,7,11) for r in ff(n))
    print('63 coordinates, full-miss profiles and disjoint supports checked')

def offsets(p):
    X=(p+19)//52
    for i in range(6):
        d=19+52*i
        hs=[h for h in ds(ff(X+i)*2) if h%d==4+11*i]
        assert bool(hs)==(i==5)
        if hs:
            h=min(hs)
            j=(h-4-11*i)//d
            g=gcd(h,X+i)
            a,c,D=h//g,(X+i)//g,13*g*g//h
            q=11+52*j
            assert dual(p,a,q*c-a,c,D)[:2]==(q,d)
            print('first i',i,'j',j,'D',D)
    for j in range(7):
        q=11+52*j
        v=(p*q+1)//52
        assert (q-1 in reach(q,ff(v)))==(j==6)
    print('first j',j)
    for i,j,r in ((1,1,43),(1,2,157),(2,1,149)):
        h=4+11*i+19*j+52*i*j
        assert h%r==0 and h//r in (1,2) and gcd(r,19*L)==1
        assert h%2 or (X+i)%2==0
        for q in range(3,20,4):
            assert (q-19-52*i)%r and (1-q*(19+52*i))%r
    assert (4+11*2+19*2+52*4)%2==0 and (X+2)%2
    print('independent first square checked')
    n=240410682961
    for offset in range(191,2384,548):
        u=(n+19)//52+offset
        h=23+63*offset
        assert gcd(h,u)==548 and (u*u%h==0)==(offset==2383)

def f1(p,cap):
    for n in range(1,cap):
        for a in divisors(n):
            D=n//a
            for q in divisors(p+4*a*n):
                if q%4!=3 or (p+q)%(4*n):continue
                b=(p+q)//(4*n)
                if b<a or (a+b)%q:continue
                c=(a+b)//q
                triple(p,1,(a,b,q))
                yield a,b,c,D,q,4*a*c*D-1,4*b*c*D-1

def check_bounds(p,m,T,r):
    cert(r)
    assert m*p+1==4*T*r and 1<m<4*T and r>4*T*T+1 and 4*m-1>T
    assert next(pairs(p,m,2),None) is None
    for j in divisors(T):
        if j%2:assert (j+p)%(4*m) and (j*r+p)%(4*m) and (j*r+1)%(4*m)
    assert m*(16*T*T+1)<4*r
    assert 16*T*T+1<K
    rows=list(f1(p,2*T))
    assert rows and all(prod(row)%r for row in rows)
    # A >= r, mC < r. Bound B sqrt(D) by an integer U, then e by E.
    J=r%4
    den=(52*r-p)**2*(J*r-1)
    num=((p+1)*13*r*2*m)**2
    U=isqrt(num//den)+1
    assert U*U*den>num and 52*r>p
    E=p*isqrt(U*U//13)//r+2
    assert r>m*m*E and (r-m*m*E)*K>4*U*U+1
    print('m r F1-rows U E upper-e',m,r,len(rows),U,E,(4*U*U+1)//(r-m*m*E))

def low(p,K):
    # d|4h+1 and h|N_d^2. Check both dual labels, without a size cutoff on e.
    ts=range(3,K+1,4)
    for d,f in zip(ts,factors64([(p+d)//4 for d in ts])):
        n=(p+d)//4
        for h in ds(f+f):
            q,s=divmod(4*h+1,d)
            if s:continue
            z=n*n//h
            e,u=divmod(p*p+4*z,d)
            assert not u and 4*z*q==d+e+2*p
            yield q,d,e

def high(p,r,k):
    lines=check_output([argv[2],str(p),str(r),str(k)],text=True).splitlines()
    print('large-d search',p,r,*lines)
    return lines

if __name__=='__main__':
    controls()
    classify()
    five(P)
    offsets(P)
    S,R=[x[-1] for x in data]
    assert pow(S,(R-1)//2,R)==R-1 and pow(R,(S-1)//2,S)==S-1
    assert all(pow(r,(P-1)//2,P)==P-1 for r in (S,R,13))
    assert all(pow(r,(P-1)//2,P)==1 for r in range(2,13))
    for m,T,r in data:check_bounds(P,m,T,r)
    assert (143,7,5327) in set(low(193,7))
    assert 'candidate d,z 7 10' in high(193,11,6)
    rows=list(low(P,K))
    print('small-d checks',len(rows),'label triples')
    assert rows and all(q*d*e%r for q,d,e in rows for r in (S,R))
    for r in (S,R):
        out=high(P,r,K)
        assert len(out)==1 and out[0].endswith(' 0')
    print('neither prime divides A B C D Q d e in either family')
