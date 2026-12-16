"""Verify candidates by scanning the alternative parameter k and direct congruences."""
from f3_powers import choices, residue
from sys import argv
from math import gcd

def check(k,i,u,v):
 a,b=11**i,13**(k-i)
 R=a*b
 r=residue(R,u,v)
 for side,h in enumerate((-r%R,-pow(r,-1,R)%R)):
  for x,D in choices(h,a,b):
   print(k,i,side,x,D)
   # z = 4Dx times the parameter l minus R and 0 < z < R.
   for ell in range(R//(4*D*x)+1,(R-1)//(2*D*x)+1):
    y,rem=divmod(R*x+ell,4*D*ell*x-R)
    if rem or y<=x:continue
    m=4*D*x*y-1
    if m%R or gcd(m//R,143)>1:continue
    B,C=(x,y) if not side else (y,x)
    if (B+C)%(m//R)==(B+u*C)%a==(B+v*C)%b==0:
     print('hit',m,B,C,D)
if __name__=='__main__':
 start,stop,offset,stride=map(int,argv[1:])
 for k in range(start,stop+1,2):
  for i in range(offset,k+1,stride):check(k,i,2,15)
