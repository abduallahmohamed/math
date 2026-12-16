"""Independent check via the two bounds on the smaller variable x."""
from math import gcd,isqrt
from sympy import factorint
from sys import argv
def search(K,u,v):
 out=set();count=0
 a=1
 while a<=K:
  b=1
  while a*b<=K:
   R=a*b
   if R>1:
    for side in (0,1):
     U,V=(u,v) if side==0 else (pow(u,-1,a),pow(v,-1,b))
     i=(-U*pow(4,-1,a))%a
     j=(-V*pow(4,-1,b))%b
     n=i+a*((j-i)*pow(a,-1,b)%b)
     while 4*n<min(K,R*R):
      count+=1
      # m+1=4Dxy, with x < y and s | x+y. Thus 2Dx < R.
      xs=[1]
      for p,e in factorint(n).items():
       xs=[x*int(p)**i for x in xs for i in range(1+int(e)//2)]
      for x in xs:
       D=n//(x*x)
       if 2*D*x>=R:continue
       # k=(x+y)/s. From 4Dkxy=R(x+y)+k and y>x we have
       # (4Dx-1)k <= 2R, since 1/y <= 1.
       for k in range(R//(4*D*x)+1,2*R//(4*D*x-1)+1):
        y,left=divmod(R*x+k,4*D*k*x-R)
        if left or y<=x:continue
        m=4*D*x*y-1
        if m>K or m%R or gcd(m//R,143)>1:continue
        B,C=(x,y) if not side else (y,x)
        if (B+C)%(m//R)==(B+u*C)%a==(B+v*C)%b==0:out.add(m)
      n+=R
   b*=13
  a*=11
 return count,sorted(out)
if __name__=='__main__':
 for u,v in ((2,1),(8,5),(6,22),(2,15)):
  K=int(argv[1]) if (u,v)==(2,15) else 12003
  print(u,v,K,search(K,u,v))
