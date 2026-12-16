"""First power in the fixed-37 small-row equation. Run with assertions."""
from math import gcd
from closure_check import divs

def tuples(L):
    out=[]
    for a in range(1,L//2+1):
        for m in range(1,2*L//(3*a)+1):
            for z in divs(L*a+m):
                b=(L*a+m)//z
                if b<a or gcd(a,b)!=1 or (z+L)%(4*a*m):continue
                c=(z+L)//(4*a*m)
                if (a+b)%m:continue
                s=(a+b)//m
                if gcd(s,L)!=1:continue
                for x,y in [(a,b),(b,a)]:
                    if (2*x+y)%L==0:
                        assert 4*c*x*y==L*s+1
                        out.append((L*s,x,y,c,m,s))
    return sorted(out)

if __name__=='__main__':
    assert (143,2,9,2,1,11) in tuples(13)
    assert not tuples(37)
    print('13 positive control',tuples(13),'37',tuples(37))
