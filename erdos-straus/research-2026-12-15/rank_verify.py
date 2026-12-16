"""Verify the two large gcds independently using the companion sequence."""
from rank_cover import CASES,exponents,power,unit,member
from subprocess import check_output
from math import gcd
from sys import argv

def check(h,e,m):
    return int(check_output([argv[1]],input=f'{h:x} {e:x} {m:x}\n',text=True),16)

S,B=exponents()
for v,x,n,a in CASES:
    if len(argv)>2 and v!=int(argv[2]):continue
    b=169*v*v-29887
    h,k=unit(b)
    f,g=member(v,x,n)
    assert gcd(b*k,f*g)==1
    for r,t in ((53,27),(487,61),(1847,462),(7853,1309),(2310,12345)):
        c,d=power(h,k,b,t,r)
        assert check(h,t,r)==gcd(c*c-1,r)
    result=check(h,S*B,f*g)
    assert result==1
    print('companion check',v,x,n,result,flush=True)
