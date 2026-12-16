"""Enumerate mixed exceptional parts for F4, F5, F7 without a bound on the other factors."""
from math import gcd,isqrt
from collections import Counter
from sys import argv
from mixed import pairs_for,least
from f3_lift import residue

def systems(R,w,u,v):
 # (family, exceptional part of first factor, multiplier U, exponent e)
 r=11 if R%11==0 else 13
 yield 5,R,R,-1
 yield 5,1,R,1
 c=1
 while c<=R:
  yield 4,c,c*R,1
  yield 7,c,c*R,2
  c*=r

def candidates(R,w,U,P,scales=(1,1)):
 L=(isqrt(U//R)+1)*scales[0]
 M=(isqrt(w*w*(U//R))+1)*scales[1]
 Q=4*w*R*L;J=4*R*M
 bound=w*U*(J+w*(Q+2))//(Q*J-w)
 q0=least(w*((-P*pow(w,-1,R))%R),w*R,1)
 j0=least(-w*pow(P,-1,R),R,w)
 for q in range(q0,Q,4*w*R):
  yield 0,q,(q+1)//4
 for j in range(j0,J,4*R):
  yield 1,j,(j+w)//4
 for t in range((-w*U)%4,bound+1,4):
  yield 2,t,(t+w*U)//4

def solve(R,w,U,P,E,scales=(1,1),stats=None):
 # Conditions q = ws, s | Ux+y, w | Ux+Ey, q = -P mod R.
 # E contains all exponents requested for the same U.
 out=set()
 for row,m,H in candidates(R,w,U,P,scales):
  if stats is not None:stats['rows']+=1
  if row==0 and gcd(m//w,143)>1:continue
  h=H
  if row==0:
   for p in (11,13):
    while h%p==0:h//=p
  if row==1:
   while (g:=gcd(h,R))>1:h//=g
  if row==2:
   while (g:=gcd(h,R))>1:h//=g
  for a,b in pairs_for(h):
   if row==0:
    k,rem=divmod(w*(U*a+b),m)
    if rem:continue
    x,y=a,b
   elif row==1:
    y,rem=divmod(w*U*a+b,m)
    if rem:continue
    x,k=a,b
   else:
    if (P*b+w*a)%R:continue
    x,rem=divmod(w*a+b,m)
    if rem:continue
    y,k=a,b
   D=H//(a*b)
   q=4*D*x*y-1
   if gcd(x*y*D,143)>1 or (q+P)%R or q%w or gcd(q//w,143)>1:continue
   assert q*k==w*(U*x+y)
   j,t=4*D*x*k-w,4*D*y*k-w*U
   assert j*y==w*U*x+k and t*x==w*y+k
   assert t*(q*j-w)==w*U*(j+w*(q+2))
   for e in E:
    if (U*x+pow(P,e,w)*y)%w==0:
     out.add((x,y,D,k,e))
 return out
def original(R,w,U,c,F,e,x,y,D,P,u,v):
 q=4*D*x*y-1
 if F==5:
  a,b=(R*x,y) if c==R else (y,R*x)
 else:
  a,b=c*x,(R//c)*D
 m=4*a*b*q
 p=residue(m,u,v)
 assert (p+q)%(4*a*b)==0 and (p-P)%(R*w)==0
 assert (p+4*a*a*b+q)%m==0 if F==4 else (p*a+b)%q==0 if F==5 else (p*p+4*a*a*b)%q==0
 return F,a,b,q
def run(R,w,u,v,stats=None,scales=(1,1)):
 P=residue(R*w,u,v)
 assert gcd(P-1,R)==1
 groups={}
 for f,c,U,e in systems(R,w,u,v):
  groups.setdefault(U,[]).append((f,c,e))
 ans=set()
 for U,group in groups.items():
  for x,y,D,k,e in solve(R,w,U,P,{e for f,c,e in group},scales,stats):
   for f,c,i in group:
    if i==e:ans.add(original(R,w,U,c,f,e,x,y,D,P,u,v))
 return ans

def direct(R,w,u,v):
 # Swap the smaller and larger variable, enumerate D and k from k*(4Dx-1) <= w*(U+1).
 P=residue(R*w,u,v);ans=set()
 for f,c,U,e in systems(R,w,u,v):
  for A,B,flip in ((U,1,False),(1,U,True)):
   upper=w*(U+1)
   for x in range(1,(upper+1)//4+1):
    if gcd(x,143)>1:continue
    for D in range(1,(upper+1)//(4*x)+1):
     if gcd(D,143)>1:continue
     for k in range(w*B//(4*D*x)+1,upper//(4*D*x-1)+1):
      y,r=divmod(w*A*x+k,4*D*x*k-w*B)
      if r or y<x or gcd(y,143)>1:continue
      q=4*D*x*y-1
      if q%w or gcd(q//w,143)>1 or (q+P)%R:continue
      X,Y=(y,x) if flip else (x,y)
      if (U*X+pow(P,e,w)*Y)%w:continue
      ans.add(original(R,w,U,c,f,e,X,Y,D,P,u,v))
 return ans

def controls():
 stats=Counter()
 for R,w in ((11,13),(13,11)):
  for u,v in ((2,15),(7,6),(8,9),(10,12),(3,2),(4,8),(7,5),(2,3)):
   a=run(R,w,u,v);b=direct(R,w,u,v)
   assert a==b,(R,w,u,v,a,b)
   stats.update(t[0] for t in a)
   print(R,w,u,v,len(a),sorted(a)[:2])
 assert stats==Counter({4:12,5:9,7:14})
 print('family controls',stats)
if __name__=='__main__':
 if len(argv)==1:controls()
 else:
  low,high=map(int,argv[1:])
  for degree in range(low,high+1):
   for i in range(1,degree):
    for R,w in ((11**i,13**(degree-i)),(13**i,11**(degree-i))):
     stats=Counter();sol=run(R,w,2,15,stats)
     print('degree',degree,'R,w',R,w,'rows',stats['rows'],'hits',len(sol),sorted(sol)[:2],flush=True)
