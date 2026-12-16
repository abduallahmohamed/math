"""Necessary conic data from the last rational reflection, for all odd powers."""
from math import gcd,isqrt
from functools import lru_cache
from external_37_conic import masks, passes

@lru_cache(None)
def divisors(n):
    return sorted({f for d in range(1,isqrt(n)+1) if n%d==0 for f in (d,n//d)})

def centers(d):
    for k in range(d*d//4+1,501*d*d//1000+1):
        e=4*k-d*d
        for c in divisors(k):
            if pow(c,18,37)!=36:continue
            for x in divisors(k//c):
                y=k//(c*x)
                U,rem=divmod((x+y)*(2*x+y),e)
                if rem or c*U<=4096:continue
                J=c*U
                assert 2*x*x+y*y+U*d*d==(4*J-3)*x*y
                for m in divisors(U):
                    n=U//m
                    if m%37 and gcd(m,n)==1:
                        yield J,c,m,n
if __name__=='__main__':
    tests=list(masks(37))
    counts=[]
    for e in range(9):
        d=2**e
        rows=set(centers(d))
        bad=[row for row in rows if passes(*row[:3],tests)[1]]
        print('d, triples, surviving triples',d,len(rows),len(bad))
        assert not bad
        counts.append(len(rows))
    assert counts==[0]*6+[72,190,563]
    assert 4096**16*199**15>37**39*100**15
    assert 37**123>9*(37**61)**2
    print('unsplit cutoff',37**61)
