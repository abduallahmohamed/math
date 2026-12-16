"""Finite arithmetic part of the overlap obstruction at prescribed p-adic residues.
No primality claim for simultaneous stripped forms.
"""
from math import gcd,isqrt
from sympy import divisors
from ratio37 import special, local, part

def bounds(d):
    # cP=(qT-D)(qU-E), P has coefficients (alpha,61,228/alpha)
    triples=[(d,4*d,57,1),(d,d,228,1),
             (d,1,228*d,1),(d,4,57*d,1),(d,d,1,228),(d,1,d,228)]
    for c,D,E,alpha in triples:
        assert D*E*alpha==228*c
        yield max(D,E)*(c*alpha+2)+61*c

def fixed(q,side,d):
    a,b=(q,1) if side=='M' else (1,q)
    X,Y=57*a+b,4*a+b
    G=special(X)*(Y//special(Y))
    if G%(4*d) or gcd(q,d)>1:return
    p=local(12*G*q)
    z=(a*p+b)//G
    assert gcd(z,4*q*d)==1
    for e in divisors(G//(4*d)):
        for x in (e,e*z):
            if side=='M':
                if not (x+d)%q:yield side,d,e
            else:
                if not (x+p*d)%q:yield 'H',d,e
                if not (p*x+d)%q:yield 'Y',d,e

def regular():
    top=max(max(bounds(d)) for d in divisors(24))
    assert top==143736
    count=0
    for q in range(3,top+1,4):
        if q%37==0 or gcd(q,15)==1:continue
        for side,X in [('N',57+q),('M',57*q+1)]:
            if X%37:continue
            count+=1
            for d in divisors(24):
                assert not list(fixed(q,side,d)),(q,side,d)
    print('regular cutoff, surviving label-side cases before divisor test',top,count)
    # This N label is deliberately outside the overlap requirement.
    assert ('Y',1,98) in list(fixed(4847,'N',1))

def exceptional(w,d,side):
    # x=w*h, y=(q+4)/h, u is the full 37-part of q, v=q/u.
    A,B,C,a,b=((w,57*d,w,w,4*d) if side=='H' else (57*w,d,16*w,4*w,d))
    U=B*(A*d+1)+A*d*(B*C+4)
    V=C*(A*d+1)+A*d*(B*C+4)
    u=37
    count=0
    while u<=U:
        limit=isqrt(u*V+4)
        for small_h in (True,False):
            residue=(-B*pow(A,-1,u) if small_h else -4*A*pow(B,-1,u))%u
            for small in range(residue,limit+1,u):
                if small%2==0:continue
                count+=1
                for v in divisors(a*small+b if small_h else d*small+C):
                    if v>V or v%37==0 or gcd(v,15)==1:continue
                    q=u*v
                    if (q+57)%(4*w*part(d,2)) or gcd(q,d)>1:continue
                    if d%3==0 and (q+4)%3:continue
                    if (q+4)%small:continue
                    h=small if small_h else (q+4)//small
                    if (A*h+B)%u or (a*h+b)%v:continue
                    X,Y=q+57,q+4
                    G=special(X)*(Y//special(Y))
                    if G%(4*d*w*h)==0:
                        raise AssertionError((q,d,side,w,h))
        u*=37**2
    return count

if __name__=='__main__':
    regular()
    for i in range(7):
        w=2**i
        print('2-part of x, small factors tested',w,
              sum(exceptional(w,d,side) for side in ('H','Y') for d in divisors(24)),flush=True)

def single37():
    # All remaining cases with just one factor 37. No bound on w.
    u=37
    total=0
    for d in divisors(24):
        top=228*(d*u*u+2)+61*d*u
        mod=512*part(d,2)
        for v in range(-57*pow(u,-1,mod)%mod,top+1,mod):
            if v%37==0 or gcd(v,15)==1 or gcd(v,d)>1:continue
            q=u*v
            if d%3==0 and (q+4)%3:continue
            total+=1
            assert not list(fixed(q,'N',d)),(q,d)
    print('single 37 beyond 2-part cutoff, (v,d) tested',total)

if __name__=='__main__':
    single37()
