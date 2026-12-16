"""Check the residual class at 43 and the complete misses at first label 215."""
from fractions import Fraction
from math import gcd
from sympy import divisors
from monotone_seed import info, step, check
from shared13 import cert

w=9287809763412198769
D=9419588158802421600
f=215
C=1722
m=4*C
u=178
assert D%(m*f)==0 and (w+f)%(m*f)==m*u
assert (w+f)%4==0 and (w+f)//4%f==141
assert gcd(C,f)==1
ds=divisors(C*C)
S={h%f for h in ds}
T={-pow(4*h,-1,f)%f for h in S}
def prodset(X,Y):
    return {i*j%f for i in X for j in Y}
def block(x):
    return {1,x,x*x%f}
def clear(L):
    E={1}
    for x in L:E=prodset(E,block(x))
    return not E&T

def patterns():
    units={v for v in range(1,f) if gcd(v,f)==1}
    A={v for v in units if clear([v,u*pow(v,-1,f)%f])}
    assert (len(S),len(A))==(53,28)
    groups=({1,6,36},{1,44},{1,214})
    B=set.union(*groups)
    assert B<=A and u not in B
    for G in groups:
        for x in G-{1}:
            assert block(x)==G
            assert all(x*y%f not in A for y in B-G)
        assert all(clear([x,u*pow(y,-1,f)%f]) for x in G for y in G)
    outside=sorted(A-B)
    pairs=[]
    for x in outside:
        for y in outside:
            if y<x:continue
            z=u*pow(x*y,-1,f)%f
            if clear([x,y,z]):
                assert z==1 and x!=y
                assert all(not clear([x,y,a]) for a in B-{1})
                pairs.append((x,y))
    assert len(pairs)==9 and clear([u]) and not clear([2,u*pow(2,-1,f)%f])
    print('allowed individual divisors',sorted(A))
    print('one exceptional occurrence, possible residues',
          [sorted({u*pow(x,-1,f)%f for x in G}) for G in groups])
    print('two exceptional occurrences',pairs)
    assert [h for h in ds if (141+h)%f==0]==[2009]
    assert D%37==0 and (w-f)%37==35 and (f+4*2009)==37*223
    assert gcd(C,37)==1 and (w+f)%37!=0
    for v in [1,214]:
        assert [t for t in ds if (141+t*v)%f==0]==([2009] if v==1 else [])

def actual():
    p=w+56*D
    U=(p+f)//m
    cert(p)
    cert(U)
    assert p%24==1 and U%f==u and U>f*(f*f+1)*C*C
    n=C*U
    assert all((4*h*U**i+1)%f for h in ds for i in range(3))
    assert ((C*C//2009)*U+2*C)%(f+4*2009)!=0
    j=2009
    assert n*n%j==0 and (n+j)%f==0 and (n+n*n//j)%f==0
    den=n,p*((n+j)//f),p*((n+n*n//j)//f)
    assert sum(Fraction(1,t) for t in den)==Fraction(4,p)
    print('p,U,F1 denominators',p,U,den)
    a=(191,439)
    assert step(p,a,47,2)==(3,63)
    print('ordinary start, error, endpoint, denominators',a,info(p,*a)[3],(3,63),check(p,3,63))

if __name__=='__main__':
    patterns()
    actual()

def complete_labels():
    # A miss at any of these labels requires every prime of each
    # shifted number to have Jacobi symbol +1 at that label.
    from sympy import jacobi_symbol
    for q in [3,7,11,15,23,31,47]:
        A=gcd((w+q)//4,D//4)
        B=gcd((w*q+1)//4,D//4)
        kernel={x for x in range(1,q) if jacobi_symbol(x,q)==1}
        assert all({v%q for v in divisors(c*c)}==kernel for c in (A,B))
        print('complete Jacobi kernel',q,A,B,len(kernel))

def conditional():
    from math import prod
    from sympy import factorint
    P=8*D*47*prod(r for r in factorint(D) if r>2)
    z=w+48*D
    z+=P*((18-z)*pow(P,-1,71)%71)
    P*=71
    r=701
    cert(r)
    z+=P*((-51-z)*pow(P,-1,r)%r)
    P*=r
    assert 0<z<P and z%D==w and P%D==0 and z%47==27
    assert gcd(P,z)==1 and z%r==r-51
    forms=[(P,z)]
    for q in list(range(3,48,4))+[215,55,71]:
        for a,b in ((1,q),(q,1)):
            if q in (55,71) and a!=1:continue
            C=gcd((a*z+b)//4,a*P//4)
            slope=a*P//(4*C)
            const=(a*z+b)//(4*C)
            assert gcd(slope,const)==1 and slope%q==0
            assert all((4*h*pow(const,i,q)+1)%q for h in divisors(C*C) for i in range(3))
            if a==1 and b<=47:
                assert all((h*pow(const,i,q)+(z+q)//4)%q for h in divisors(C*C) for i in range(3))
            if (a,b)==(1,215):assert C==1722
            forms.append((slope,const))
    assert len(forms)==29
    assert all(a*y!=b*x for i,(a,b) in enumerate(forms) for x,y in forms[:i])
    bad=factorint(P)
    assert all(n in bad or any(n%j==0 for j in range(2,n)) for n in range(2,30))
    assert all(c%ell for ell in bad for a,c in forms)
    print('conditional progression',z,P,'forms',len(forms))
    for p in [z,z+P]:
        assert info(p,51,55)[2:4]==(701,0)
        assert step(p,(2855,2859),701,1)==(51,55)
        check(p,51,55)

if __name__=='__main__':
    complete_labels()
    conditional()


def frozen():
    rows=set()
    for a in divisors(D//32):
        x=a if a%4==3 else -a
        for j in divisors(gcd((w+x)//4,D//4)):
            for y in (4*j,-4*j):
                if x+y>0 and (w+y)%a==0:
                    assert gcd(x,y)==1 and D%abs(x*y)==0
                    rows.add((x,y,x+y))
    assert len(rows)==14
    assert {f for x,y,f in rows}=={3,7,11,15,23,47,55,71}
    print('all signed pairs with product dividing period',sorted(rows))

if __name__=='__main__':frozen()
