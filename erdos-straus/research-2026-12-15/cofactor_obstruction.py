"""Finite part of a conditional obstruction. No primality conjecture is tested."""
from math import gcd,prod
from itertools import combinations
from sympy import divisors,primerange
from sympy.ntheory.modular import crt

def small_axes(p0,M):
    f1=f2=0
    for n in divisors(984):
        assert M%(4*n)==0
        for D in divisors(n):
            if D>=82:continue
            c=4*n*n//D
            for m in divisors(gcd(p0+c,M)):
                if (m+p0)%(4*n)==0 or (m+1)%(4*n)==0:f1+=1
            for m in divisors(1+c):
                if (m+p0)%(4*n)==0:f2+=1
    return f1,f2

def check_forms():
    primes=list(primerange(2,54))
    L=prod(l**15 for l in primes if l not in (2,7,41))
    p,M=map(int,crt([512,7,1681,L],[33,4,35,1]))
    assert p%3936==1921 and p%47==1 and M%3936==0
    assert (-p)%32==31 and 47%32!=31
    inputs=[(n,D,4*n*n//D) for n in divisors(984) for D in divisors(n) if D<82]
    shifts=sorted({c for n,D,c in inputs})
    assert (len(inputs),len(shifts))==(68,50)
    assert small_axes(p,M)==(0,0)
    assert all(x>0 for x in small_axes(5,M))
    print('small axes: 68 pairs, 50 distinct constants, no survivors; control p0=5',small_axes(5,M))
    assert (p+47)%1968==M%1968==(7*p+1)%328==M%328==0
    forms=[(M,p),(M//1968,(p+47)//1968),(7*M//328,(7*p+1)//328)]
    for c in shifts:
        g=gcd(M,p+c)
        forms.append((M//g,(p+c)//g))
    assert len(forms)==53
    assert all(a>0 and b>0 and gcd(a,b)==1 for a,b in forms)
    assert all(a*d!=b*c for (a,b),(c,d) in combinations(forms,2))
    for l in primes:
        allowed=[k for k in range(l) if all((a*k+b)%l for a,b in forms)]
        assert allowed
        print('prime',l,'allowed residues',len(allowed),'of',l)
    print('53 primitive nonproportional forms; larger primes have at most 53 forbidden residues')

def large_axes():
    for bound,b,g,e in [(984,1,1968,47),(984,7,328,1)]:
        cap1=b*(1969*81+bound*e)
        cap2=b*(b*e*(4*bound**2+1)+4*bound**2*e**2)
        assert max(cap1,cap2)<9_000_000_000
        print('large factor',bound,'F1 and F2 upper bounds for positive h',cap1,cap2)
        for a in divisors(bound):
            for D in divisors(a):
                if D>=82:continue
                if g%(4*a*b)==0:
                    assert b==1 and (a*a+984**2*D)%47!=0
                # h*B*D=ae would require B dividing ae.
                assert all((4*a*b*B-g)*B*D!=a*e for B in divisors(a*e))
                if b==7 and 82%a==0:
                    assert (82//a-a//D)%7!=0

if __name__=='__main__':
    assert 1968*328==4*161376 and 161376%330 and 47*7-1==328
    large_axes()
    check_forms()
