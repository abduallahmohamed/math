"""Exhaustive small positive controls for the two gcd inequalities, including swaps."""
from prefix_exit import cert, targets
from math import gcd
from collections import Counter
from sympy import primerange

def test(p,f,Q):
    H=(f*Q-1)//4;N=(p+f)//4;a=gcd(H,N)
    b=H//a;k=N//a;s=a//b
    B=k*Q-b
    assert f*Q==4*s*b*b+1 and p*Q+1==4*s*b*B
    assert gcd(b,k)==gcd(k,B)==1 and B!=b and pow(s,p//2,p)==p-1
    if B<b:assert 2*s*k*B<p and b>k
    else:assert 2*s*b*k<p
    for e in [-1,1]:
        v=abs(b-e*k)
        if not v:continue
        g=gcd(p+e,v);j=(p+e)//g;c=v//g
        if B<b:
            w=(j*k+c)*B-e*c*k
            assert w and w%b==0
            assert g<=(j+2-e)*k*B
        if e==1:assert 2*s<j*(j+1)
        else:assert 2*s<=j*(j+3)
        if c==1:assert p<=152*j**5
    return (B<b,(b>k)-(b<k))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    C=Counter()
    for p in primerange(73,1300):
        if p%24!=1:continue
        cert(p)
        C.update(test(p,f,Q) for f,Q in targets(p))
    assert len(C)==4
    print(C)
