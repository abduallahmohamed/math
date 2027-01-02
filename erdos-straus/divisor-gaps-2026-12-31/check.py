"""Exact controls for selected constructions. Run without -O."""
from math import gcd,isqrt
def squarefree(y):
    return all(y%(d*d) for d in range(2,isqrt(y)+1))
def walk(k,y,c,b):
    x={0:1,1:b}
    for i in range(1,39):
        x[i+1]=(k*y-2)*x[i]-2*c-x[i-1]
    for i in range(0,-38,-1):
        x[i-1]=(k*y-2)*x[i]-2*c-x[i+1]
    return x
def check(x,i,k,y,c):
    P=x[i]+c
    assert x[i]%4==0 and P>1 and P%24==1
    R=x[i]//4
    z=(P*k*R+1)//4
    n,m=sorted((P+x[h])//4 for h in (i-1,i+1))
    assert min(R,n,m,z)>0 and 4*z==P*k*R+1
    assert gcd(P,n*m)==1 and gcd(n,m,P*z)==y
    assert n*m==y*z and n+m==y*k*R
    assert 4*n*m*z==P*z*(n+m)+n*m
    assert 4*n*m*(z+1)!=P*(z+1)*(n+m)+n*m
    return P
lower=upper=skip=0
for h in range(220):
    y=17+84*h
    b=(y+4)//7
    c=6*b-5
    x=walk(7,y,c,b)
    for i in range(-36,37):
        assert (x[i]%8==4 and (x[i]+c)%24==1)==(i%12==2)
    p=x[2]+c
    L=2*b-1
    assert p==49*b*b-36*b+4 and (4*p+7)%L==0 and (L+2*p)%7==0
    if not squarefree(y):
        skip+=1
        continue
    for i in range(-34,37,12):
        P=check(x,i,7,y,c)
        assert 6*y==7*c+11 and P>=b**abs(i)
        lower+=1
    if h==0:
        assert all((x[i]+c)%17==14 for i in [-10,14])
        assert x[-10]+c==360372507646466607889
for y in range(71,72*220,72):
    if not squarefree(y): continue
    B=y+4
    check(walk(B//3,y,-B,3),8,B//3,y,-B)
    upper+=1
print('Checked equality rows below, above, nonsquarefree lower parameters skipped:', lower,upper,skip)
