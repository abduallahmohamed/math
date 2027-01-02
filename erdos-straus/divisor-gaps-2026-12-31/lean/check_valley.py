"""Check residue orbits, constructive rows and an independent Lucas certificate."""
from math import isqrt,prod
from fractions import Fraction

def prime_small(r):
    return r>=2 and all(r%i for i in range(2,isqrt(r)+1))

def construct(b,lo,hi):
    y=7*b-4;c=6*b-5
    assert b>=3 and b%12==3
    X={0:1,1:b}
    for i in range(1,hi+1):X[i+1]=(7*y-2)*X[i]-2*c-X[i-1]
    for i in range(0,lo-1,-1):X[i-1]=(7*y-2)*X[i]-2*c-X[i+1]
    for i in range(lo,hi+1):
        a,x,d=X[i-1],X[i],X[i+1]
        assert min(a,x,d)>0 and (a+x+c)**2+4*y==7*y*a*x
        p=x+c
        assert (p%24==1 and x%16==4)==(i%12==2)
        if i%12!=2:continue
        assert x%y==1 and (p+b)%y==0 and (p+a)%4==(p+d)%4==0
        n,m=sorted(((p+a)//4,(p+d)//4))
        R=x//4;s=7*R
        assert (p*s+1)%4==0
        z=(p*s+1)//4
        assert n*m==y*z and n+m==y*s and 7*c+11==6*y
        assert Fraction(1,n)+Fraction(1,m)+Fraction(1,p*z)==Fraction(4,p)
        yield (i,p,n,m,z,R,s)

def test():
    for b in [3,15,27,39]:
        x,z=1,b;y=7*b-4;c=6*b-5
        residues=[]
        for idx in range(12):
            residues.append(x)
            x,z=z,((7*y-2)*z-2*c-x)%48
        assert (x,z)==(1,b)
        print('b mod 48',b,'period modulo 48',residues)
    count=sum(1 for b in range(3,1203,12) for row in construct(b,-60,60))
    print('Exact fraction checks including composite inputs',count)
    w=next(row for row in construct(3,-10,2) if row[0]==-10)
    i,p,n,m,z,R,s=w
    print('Index, prime, n,m,z,R,s',w)
    factors=[2,2,2,2,3,31151,206077,75167,15559]
    assert prod(factors)==p-1 and all(prime_small(r) for r in factors)
    assert pow(17,p-1,p)==1
    for r in sorted(set(factors)):
        residue=pow(17,(p-1)//r,p)
        print('Lucas test',r,residue)
        assert residue!=1
    assert p%840==289 and m%p and n%p
    assert next(l for l in range(2,18) if pow(l,p//2,p)==p-1)==17
    print('Alternative at 3, p+3 divisible by 68', (p+3)%68==0)
    t=(p+3)//68
    assert sum(Fraction(1,r) for r in (17*t,6*p*t,102*p*t))==Fraction(4,p)
if __name__=='__main__':test()
