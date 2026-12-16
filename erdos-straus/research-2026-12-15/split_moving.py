"""Two-factor tests for p+4a². Run from this directory with nice -n 10."""
from math import gcd,isqrt
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile
from sympy import isprime,sqrt_mod,divisors
from normalized_prime import q_rows,setup,crt
from fixed_d_axes import verify,rows
from all_axes import scan
from dual import pairs

def balanced(a,t,v,D):
    """Single test per D for a multiple of t, assuming the split conditions."""
    if isqrt(D)**2==D or 16*D*(t+a*a)>(v+5)**2:return
    root=sqrt_mod(a*a*pow(D,-1,t),t)
    if root is None:return
    A=min(root,t-root)
    M=D*A
    h,r=divmod(M*A-a*a,t)
    assert r==0 and h>0 and 2*A<t
    L=(v+4*M-1)//(4*M)
    j=4*M*L-v-4*h
    if j<=0 or L%j:return
    row=(j*t,A,L*t-A,L//j,D)
    verify(t*v-4*a*a,1,row)
    return row

def split_conditions(a,t,v):
    p=t*v-4*a*a
    assert all(isprime(w) for w in (p,t,v)) and t!=v
    assert p%24==1 and t%4==v%4==3 and t>a*a
    assert v<4*t-1 and (v+1)%(4*a)!=0
    if (t+1)%(4*a):assert all((q+p)%(4*a) for q in (1,t,v,t*v))
    return p

def complete(exe,p):
    data=subprocess.check_output([exe,str(p)],text=True)
    plain={tuple(map(int,s.split())) for s in data.splitlines()}
    assert len(plain)==len(data.splitlines())
    alt=scan(p)
    assert plain=={(f,*r) for f in (1,2) for r in alt[f]}
    for f,*r in plain:verify(p,f,r)
    return plain

def fields(p,row):
    f,Q,A,B,C,D=row
    w=1 if f==1 else p
    return (Q,A,B,C,D,4*A*C*D-w,4*B*C*D-w)

def complete_cases():
    with tempfile.TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'check')
        subprocess.run(['cc','-std=c99','-O2','-Wno-nullability-completeness','split_complete.c','-o',exe],check=True)
        for t,v in [(419,907),(739,1931),(1171,2267)]:
            p=split_conditions(8,t,v)
            assert p==split_conditions(8,v,t) and p%96==1
            if p!=2654401:assert p%3936==1921
            full=complete(exe,p)
            labels=sorted(r for r in full if any(gcd(x,t*v)>1 for x in fields(p,r)))
            if p==1426753:
                assert not labels and (1,7,10,35669,5097,1) in full
                assert (sum(r[0]==1 for r in full),sum(r[0]==2 for r in full))==(94,200)
            elif p==2654401:
                assert not labels and (2,15,1,509,34,19556) in full
                assert not any(list(pairs(p,q,f)) for q in (3,7,11) for f in (1,2,6))
                assert (sum(r[0]==1 for r in full),sum(r[0]==2 for r in full))==(37,94)
            else:
                witness=(2,632967,5,632962,1,18989)
                assert witness in labels and fields(p,witness)[-1]%907==0
            print('complete',p,'F1 F2',*[sum(r[0]==f for r in full) for f in [1,2]],'rows using either factor',labels)
            for x,y in [(t,v),(v,t)]:
                cap=(y+5)**2//(16*(x+64))
                hits={row for D in range(1,cap+1) if (row:=balanced(8,x,y,D))}
                assert hits=={r[1:] for r in full if r[0]==1 and r[1]%x==0}

def positive_cases():
    for t,v,D,j in [(188797403,173827891,3,1),(188707,201731,11,5)]:
        p=split_conditions(8,t,v)
        assert p==split_conditions(8,v,t)
        row=balanced(8,t,v,D)
        assert row and row[0]==j*t and gcd(row[1],row[2])==1
        assert row[1]**2*D==t+64
        if j==1:assert p%3936==1921
        else:
            assert not list(pairs(p,t,1)) and not list(pairs(p,v,1))
        assert tuple(row[1:]) in list(pairs(p,j*t,1))
        print('moving split',p,t,v,row)
    # Sharp threshold when C=j=h=1.
    for a,D,A in [(1,2,8),(8,63,37)]:
        t=D*A*A-a*a
        v=4*D*A-5
        assert (v+5)**2==16*D*(t+a*a)
        verify(t*v-4*a*a,1,(t,A,t-A,1,D))
    # Extending the bounds to dual labels is invalid.
    for a,t,v,row in [(5,59,127,(31,29,64,3,1)),(4,3583,71,(135,64,71,1,14))]:
        p=split_conditions(a,t,v)
        verify(p,1,row)
        q,A,B,C,D=row
        assert ((4*A*C*D-1)*(4*B*C*D-1))%t==0
        assert D==1 or (v+5)**2<16*D*(t+a*a)

def root_cases():
    for p in [15289,187441]:
        assert p%24==1 and isprime(p) and pow(31,(p-1)//2,p)==p-1
        assert not any(list(pairs(p,q,f)) for q in (3,7) for f in (1,2,6))
        factors=(41,373) if p==15289 else (5,37489)
        assert factors[0]*factors[1]==p+4
        hit=set()
        for t in factors:
            assert t%4==1 and isprime(t)
            roots=sqrt_mod(-pow(124,-1,t),t,all_roots=True)
            assert len(roots)==2
            part=set(q_rows(p,t,31))
            print('root case',p,t,roots,sorted(part))
            hit.update(part)
        assert hit=={r for _,r in rows(p,31,2)}
        assert hit==(set() if p==15289 else {(95,6,23934,252,31)})

def fixed_split():
    from sympy import primerange
    from cofactor_obstruction import small_axes
    p0,M,cg=setup()
    p,N=map(int,crt([M,59,67],[p0,39,8]))
    assert p%M==p0 and N==M*59*67
    assert small_axes(p,N)==(0,0)
    for z in [p,p+N]:
        v=(z+256)//59
        assert 59*v==z+256 and (z%32,59%32,v%32)==(1,27,19)
        B=(z+59)//268
        C=(z+18015)//15812
        verify(z,1,(59,67,B,C,1))
        assert (z+17956)%15812!=0
    forms=[(N,p),(N//1968,(p+47)//1968),(7*N//328,(7*p+1)//328)]
    for c,g in cg:
        G=gcd(p+c,N)
        assert G==(59 if c==256 else g)
        forms.append((N//G,(p+c)//G))
    assert len(forms)==53 and all(gcd(a,b)==1 for a,b in forms)
    assert all(a*d!=b*c for (a,b),(c,d) in combinations(forms,2))
    exceptions={}
    for l in [*primerange(2,54),59,67]:
        good=sum(all((a*k+b)%l!=0 for a,b in forms) for k in range(l))
        assert good
        if good<l:exceptions[l]=good
    assert exceptions=={7:2,59:58}
    print('split at 59: A=67, D=1, 53 forms, allowed counts below full',exceptions)

def reciprocity_control():
    from sympy import legendre_symbol,factorint
    p=3361
    assert isprime(p) and p%24==1
    P,R=p+4,p+16
    assert factorint(P)=={5:1,673:1} and factorint(R)=={11:1,307:1}
    edges={(r,t) for r in factorint(P) for t in factorint(R) if legendre_symbol(t,r)==-1}
    assert edges=={(5,307),(673,307),(673,11)}
    full=scan(p)
    mins=tuple(min(A*D for q,A,B,C,D in full[f]) for f in (1,2))
    assert mins==(25,29)
    print('reciprocity path 5-307-673-11; minimum AD',mins)

def algebra_controls():
    # Check both signs and both orientations in the divisor-count argument.
    from sympy import primerange
    seen=set()
    for p in primerange(73,370):
        if p%24!=1:continue
        for Q,x,y,C,D in scan(p)[1]:
            for A,B in ((x,y),(y,x)):
                for c in (4,8,16,32,64,256):
                    d=4*A*C*D-1
                    t=gcd(p+c,d)
                    if t==1 or A==c*C:continue
                    assert (A-c*C)%t==(4*A*A*D-c)%t==(4*c*C*C*D-1)%t==0
                    assert ((Q-c)**2-4*c*B*B*D)%t==0
                    G=gcd(abs(A-c*C),4*c*C*C*D-1)
                    J,K=(A-c*C)//G,(4*c*C*C*D-1)//G
                    H,r=divmod(K*B-J,C)
                    assert H and not r and K*(Q-c)==4*c*C*D*J+H
                    assert gcd(4*c*C*J,K)==1
                    seen.add((A>B,J>0))
    print('dual-label control (larger A, positive J)',sorted(seen))
    assert {s for _,s in seen}=={True,False}

if __name__=='__main__':
    complete_cases()
    positive_cases()
    root_cases()
    fixed_split()
    reciprocity_control()
    algebra_controls()
