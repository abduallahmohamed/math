"""Historical prototype. Checks only the least y residue. Use local11.py in the dated snapshot for complete checks."""
from model11 import *
from sympy import factorint
from fractions import Fraction
def calc(q,u,v):
 p=1
 for r,a in ((11,u),(13,v)):
  s,t=strip(q,r)
  if t>1:p+=(a.numerator*pow(a.denominator,-1,t)-p)*pow(s,-1,t)%t*s
 p%=q
 for j in (0,1):
  H=(q+1)//4
  for r,a in ((11,u),(13,v)):
   H=strip(H,r)[0]*strip(q*a.numerator+a.denominator if j else q*a.denominator+a.numerator,r)[1]
  C=(1 if j else p)*pow(4*H,-1,q)%q
  if p==C==1 and H<q-1:continue
  for d in (1,) if j else (1,p):
   for t in (1,C,pow(C,-1,q)):
    k=(-t*pow(d,-1,q))%q
    for x in div(H):
     y=(k*x)%q
     if H%(x*y)==0:return j,H,t,d,x,y
if __name__=='__main__':
 u,v,K=sys.argv[1:]
 u,v=Fraction(u),Fraction(v)
 print(u,v,next(((q,z) for q in range(3,int(K)+1,4) if (z:=calc(q,u,v))),None))
