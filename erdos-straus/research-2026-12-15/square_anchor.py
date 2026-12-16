"""Exact local certificates. No simultaneous primality conjecture is tested here."""
from math import gcd, lcm, prod
from sympy import jacobi_symbol, primerange
from sympy.ntheory.modular import crt
from anchor25 import cert, divs, ff, witness
from dual import pairs

def J(x,m):
    return int(jacobi_symbol(x,m))

def controls():
    p,L=821209,34217
    cert(p);cert(L)
    assert p==24*L+1
    for A in (1,2,3,6):
        H=6*L//A
        for n in (H+1,p-H):
            assert not any((4*A*A*x+1)%(4*A-1)==0 for x in divs(n))
        assert not any((d+p)%(4*A)==0 for d in divs(A*p+1))
    assert all(next(pairs(p,q,f),None) is None for q in range(3,20,4) for f in (1,2,6))
    row,den=witness(p,3,18,23,2)
    assert row==(2,3,107115,18,3802,5951)
    print('12 shortcuts and 15 early tests miss',p,'outside row',row,den)
    for q,h in [(3,1),(7,4),(11,45),(23,72)]:
        squares={i*i%q for i in range(1,q)}
        gap=squares-{x%q for x in divs(h)}
        assert gap==({16} if q==23 else set())
        assert all(J(r,q)==1 for r in ff(h))
        print('q',q,'core',h,'missing squares',sorted(gap))
    assert (-6*pow(16,-1,23))%23==14 and pow(14,3,23)==7
    assert {a*pow(b,-1,23)%23 for a in divs(12) for b in divs(12)}==squares
    for side,L in enumerate((10837,29867)):
        p=24*L+1
        cert(p);cert(L)
        assert L%5==2 and L%7 in (1,5)
        R=((23 if side else 1)*L+1)//2
        factors=ff(R)
        assert [r%23 for r in factors]==[14]*(side+1)
        assert not any((x+6)%23==0 for x in divs(72*R))
        a,b=4,3*factors[0]
        assert (a+b)%23==0 and 12*R%(a*b)==0
        C=(a+b)//23
        D=12*R//(a*b)
        assert (a,b,C,D) in pairs(p,23,1+side)
        d=4*a*C*D-(p if side else 1)
        row,den=witness(p,a,C,d,1+side)
        print('exception',('d','Q')[side],p,'R factors',factors,'unrestricted',row,den)

def endpoint_checks():
    for p,minimum in [(821209,2),(1124403289,3)]:
        L=(p-1)//24
        cert(L);cert(p)
        assert L>8 and L%35 in (12,22) and 24*L+1==p
        F=6*L
        assert [A for A in divs(F) if F>=3*A*A-4*A]==[1,2,3,6]
        for i in range(1,minimum+1):
            rows=set()
            for A in (1,2,3,6):
                H=F//A
                q=4*A*i-1
                for d in divs(A*p+i):
                    if (d+p)%(4*A*i)==0:rows.add(witness(p,A,i,d,2)[0])
                for side,n in enumerate((H+i,p*i-H)):
                    for D in divs(n):
                        other,r=divmod(4*A*A*D+1,q)
                        if r:continue
                        d=other if side else q
                        rows.add(witness(p,A,(p+d)//(4*A*D),d,2)[0])
            assert bool(rows)==(i==minimum)
        for _,A,B,C,D,Q in rows:
            d=4*A*C*D-p
            j,k=(d+1)//(4*A),(Q+1)//(4*A)
            assert min(j,k,C)==i
            assert F==4*A*C*j*k-C*(j+k)-A*j
            assert F>=4*A*i**3-2*i*i-A*i
        if i==3:assert (2,1,197,18,15695985,11) in rows
        print('minimum of j,k,C over all A dividing F',p,i,'example',min(rows))

def pin(t,seven):
    # All three shift tests to 24t-1 and both orientations for A|6, C<=t.
    forms=[]
    for q in range(3,24*t,4):
        forms.extend([(6,(1+q)//4,q,0),(6*q,(1+q)//4,q,0)])
    for A in (1,2,3,6):
        for C in range(1,t+1):
            forms.extend([(24*A,A+C,4*A*C,A*C),(24*C,A+C,4*A*C,A*C)])
    B=max(7,len(forms)+2,24*t)
    primes=list(primerange(2,B+1))
    P=prod(primes)
    s=int(crt([72]+primes[2:],[5]+[seven if r==7 else 2 for r in primes[2:]])[0])
    L=(s*s-1)//24
    assert 24*L+1==s*s and gcd(L*s,P)==1
    assert L%5==2 and L%7==(1 if seven==2 else 5)
    M=P
    data=[]
    for a,b,m,ac in forms:
        x=a*L+b
        for r in primes:
            if x%r==0:
                if ac==0:assert J(r,m)==1
                elif gcd(r,m)==1:assert J(-ac,r)==1
                while x%r==0:x//=r
        u=(a*L+b)//x
        assert gcd(x,P)==1 and gcd(m,P)>1
        if ac:
            assert J(-ac,x)==1
            assert J(-ac,(-s*s)%m)==J(-ac,m-1)==-1
        else:
            assert J(x,m)==1 and J(-1,m)==J(-s*s,m)==-1
        M=lcm(M,u*m*P)
        data.append((a,b,m,u,x))
    lines={(M,L),(24*M,s*s)}
    for a,b,m,u,x in data:
        assert M%(u*m*P)==0 and gcd(a*M//u,x)==1
        assert (a*(L+M)+b)//u==x+a*M//u
        lines.add((a*M//u,x))
    assert len(lines)<=B and all(gcd(x,P)==1 for a,x in lines)
    assert all(gcd(a,x)==1 for a,x in lines)
    assert all(a*d!=b*c for a,b in lines for c,d in lines if (a,b)!=(c,d))
    for a,x in lines:
        for r in primes:
            while a%r==0:a//=r
        assert a==1
    print('local certificate only','T',t,'L mod 35',L%35,'B',B,'lines',len(lines),
          'step digits',len(str(M)),'anchor s',s)

if __name__=='__main__':
    controls()
    endpoint_checks()
    for r in (2,3):pin(2,r)
