"""Pell family with A split over two entries, and a direct shift-11 obstruction."""
from math import gcd,isqrt,lcm
from sympy.ntheory.modular import crt
from shared13 import base,L
w=147251
b=w*w-209*143
f,c,g,e=1281,-188628401,763733,-112460370477
assert b==21682827114 and c*g-f*e==104
assert c*c-b*f*f==247 and e*e-b*g*g==18348341583

def unit():
    # Positive norm-one unit by the continued fraction of sqrt(b).
    a=isqrt(b)
    h,r=1,0
    k,s=0,1
    u,t,j=0,1,a
    for i in range(1,1857):
        h,r=h*j+r,h
        k,s=k*j+s,k
        u=t*j-u
        assert (b-u*u)%t==0
        t=(b-u*u)//t
        j=(a+u)//t
        if t==1 and i%2==0:
            assert h*h-b*k*k==1
            return h,k,i
    raise AssertionError

def coords(H,K):
    F,G=-f*H-c*K,-g*H-e*K
    T,U=-f*b*K-c*H,-g*b*K-e*H
    A=F*G
    Y=4*F*U+208
    S=210+4*w*A
    return F,G,T,U,A,Y,S

def check(H,K):
    F,G,T,U,A,Y,S=coords(H,K)
    assert T*G-F*U==104 and Y==4*T*G-208 and T*U-b*A==105*w
    d,r=divmod(S+Y,22)
    q,s=divmod(S-Y,38)
    assert not r and not s and d%572==123 and q%572==479
    assert A>0 and q*d==1+572*A*A and d>0
    assert (4*b*A+210*w)**2-b*Y*Y==(210*w)**2-b*208**2
    return F,G,A,d,q

def main():
    h,k,n=unit()
    print('unit step, bit lengths',n,h.bit_length(),k.bit_length())
    assert check(1,0)[2:]==(978341973,18051871,30328796678659)
    assert h%242==147 and k%242==114
    # Positive signs of F,G from this first power on.
    assert min(coords(h,k)[:2])>0
    H,K=1,0
    for _ in range(5):H,K=h*H+b*k*K,k*H+h*K
    assert H*H-b*K*K==1
    F,G,A,d,q=check(H,K)
    assert gcd(A,19*L)==1 and A%L==3659693 and d%L==4249511
    assert F==gcd(A,d-19) and G==gcd(A,11*d-1)
    assert gcd(F,G)==1 and min(F,G)>1
    print('power 5, bits of A,F,G',A.bit_length(),F.bit_length(),G.bit_length())
    print('residues A,d mod L, F mod 19, G mod 11',A%L,d%L,F%19,G%11)
    for x,ts in base.items():
        for t in ts:
            # Combine the small overlap first, avoiding inverse computation on repeated huge numbers.
            m=572*A*A
            small=int(crt([L,19],[x,t])[0])
            p0=572*A-d
            l=19*L//572
            p=p0+m*(((small-p0)//572)*pow(A*A,-1,l)%l)
            assert p%L==x and p%19==t and gcd(p,l*m)==1
            C=(p+d)//(572*A)
            assert gcd(A,C)==1 and 572*A*C==p+d
            alpha,beta=(p+19)//260,(11*p+1)//156
            assert gcd(A,alpha)==F and gcd(A,beta)==G
            B=q*C-A
            assert B>0 and 572*A*B==p*q+1
            # The short shift is a genuine F2 row in each class.
            a,b1=(3*G,13) if G%11==3 else (G,3)
            assert (a+b1)%11==0 and (p*11+1)%(4*a*b1)==0
    print('11 reduced classes verified as congruences')
    H,K=1,0
    hits=[]
    for i in range(1,111):
        H,K=(147*H+b*114*K)%242,(114*H+147*K)%242
        F,G,T,U,A,Y,S=coords(H,K)
        if (S+Y-44)%242==0:hits.append(G%11)
        if (H,K)==(1,0):break
    assert i==110 and sorted(hits)==[3]*11+[8]*11
    print('period',i,'d=2 mod11 leaves G mod11 counts',[(r,hits.count(r)) for r in sorted(set(hits))])
if __name__=='__main__':main()
