"""Explicit identity families for 4/n = 1/x + 1/y + 1/z, valid for every positive integer n in the stated class.

Two shapes of solution (A,B,C,D positive integers):
  shape I  : 4ABCD = A + B + nC      =>  4/n = 1/(nBCD) + 1/(nACD) + 1/(ABD)
  shape II : 4ABCD = n(A + B) + C    =>  4/n = 1/(BCD)  + 1/(ACD)  + 1/(nABD)
Families = ways of fixing some parameters and solving for the rest (cf. Salez 2014, Prop. 3):
 F0 (q)      : n = 0 (mod q), q prime        scale a fixed triple of q by n/q
 F1 (A,B,E)  : E | A+B,  n = -E (mod 4AB)                       shape I : D=(n+E)/(4AB), C=(A+B)/E
 F2 (A,B,k)  : k | A+B,  n*k = -1 (mod 4AB)                     shape II: D=(nk+1)/(4AB), C=(A+B)/k
 F3 (B,C,D)  : n*C = -B (mod 4BCD-1)                            shape I : A=(B+nC)/(4BCD-1)
 F4 (B,D,E)  : n = -(4B^2 D + E) (mod 4BDE)                     shape I : C=(n+4B^2D+E)/(4BDE), A=E*C-B
 F5 (B,C,F)  : n = -F (mod 4BC) and n*B = -C (mod F)            shape II: D=(n+F)/(4BC), A=(nB+C)/F
 F6 (B,D,F)  : F | 4B^2 D+1,  n = -F (mod 4BD)                  shape II: C=(n+F)/(4BD), A=(nB+C)/F
 F7 (C,D,F)  : n = -F (mod 4CD) and n^2 = -4C^2 D (mod F)       shape II: B=(n+F)/(4CD), A=(nB+C)/F
triple(n, fam, params) recomputes the decomposition and checks it with exact rational arithmetic,
so no entry is trusted: an invalid entry raises."""
from math import gcd
from fractions import Fraction
from sympy import divisors
def _check(n,t):
    assert all(isinstance(v,int) and v>0 for v in t) and sum(Fraction(1,v) for v in t)==Fraction(4,n); return tuple(sorted(t))
_Q={}
def small_triple(q):
    if q not in _Q:
        x=q//4+1
        while q not in _Q:
            r=Fraction(4,q)-Fraction(1,x); a,b=r.numerator,r.denominator
            for d in divisors(b*b):
                if (d+b)%a==0 and (b*b//d+b)%a==0: _Q[q]=(x,(d+b)//a,(b*b//d+b)//a); break
            x+=1
    return _Q[q]
def triple(n,fam,par):
    I=lambda A,B,C,D:(n*B*C*D,n*A*C*D,A*B*D); II=lambda A,B,C,D:(B*C*D,A*C*D,n*A*B*D)
    def div(a,b): assert b>0 and a%b==0 and a>0,(n,fam,par); return a//b
    if fam==0: q,=par; m=div(n,q); t=tuple(v*m for v in small_triple(q))
    elif fam==1: A,B,E=par; t=I(A,B,div(A+B,E),div(n+E,4*A*B))
    elif fam==2: A,B,k=par; t=II(A,B,div(A+B,k),div(n*k+1,4*A*B))
    elif fam==3: B,C,D=par; t=I(div(B+n*C,4*B*C*D-1),B,C,D)
    elif fam==4: B,D,E=par; C=div(n+4*B*B*D+E,4*B*D*E); A=E*C-B; assert A>0; t=I(A,B,C,D)
    elif fam==5: B,C,F=par; D=div(n+F,4*B*C); t=II(div(n*B+C,F),B,C,D)
    elif fam==6: B,D,F=par; C=div(n+F,4*B*D); t=II(div(n*B+C,F),B,C,D)
    elif fam==7: C,D,F=par; B=div(n+F,4*C*D); t=II(div(n*B+C,F),B,C,D)
    return _check(n,t)
def _crt(r1,m1,r2,m2): return (r1+m1*((r2-r1)*pow(m1,-1,m2)%m2))%(m1*m2)
def entries(m):
    """all (residue mod m, family, params) whose modulus is exactly m (untested; use tested_entries)"""
    out=[]
    if m>=5 and all(m%d for d in range(2,int(m**.5)+1)): out.append((0,0,(m,)))
    if m%4==0:
        t=m//4
        for A in divisors(t):
            B=t//A
            for E in divisors(A+B): out.append(((-E)%m,1,(A,B,E)))
            for k in divisors(A+B):
                if gcd(k,m)==1: out.append(((-pow(k,-1,m))%m,2,(A,B,k)))
            Bq,Dq=A,B                                            # F6: m = 4*B*D
            for Fv in divisors(4*Bq*Bq*Dq+1): out.append(((-Fv)%m,6,(Bq,Dq,Fv)))
        for X in divisors(t):
            for Y in divisors(t//X):
                Zv=t//(X*Y)
                out.append(((-(4*X*X*Y+Zv))%m,4,(X,Y,Zv)))       # F4: (B,D,E)=(X,Y,Z), m=4BDE
                if Zv>1 and gcd(Zv,4*X*Y)==1:
                    out.append((_crt((-Zv)%(4*X*Y),4*X*Y,(-Y*pow(X,-1,Zv))%Zv,Zv),5,(X,Y,Zv)))   # F5: (B,C,F)=(X,Y,Z)
                    for u in range(Zv):                          # F7: (C,D,F)=(X,Y,Z)
                        if (u*u+4*X*X*Y)%Zv==0: out.append((_crt((-Zv)%(4*X*Y),4*X*Y,u,Zv),7,(X,Y,Zv)))
    if m%4==3:
        t=(m+1)//4
        for B in divisors(t):
            for C in divisors(t//B):
                D=t//(B*C); out.append(((-B*pow(C,-1,m))%m,3,(B,C,D)))
    return out
def tested_entries(m):
    """entries that really produce exact triples for three large n in the class"""
    good={}
    for s,f,par in entries(m):
        if s in good: continue
        try:
            for j in (10**6+1,10**9+7,10**12+39): triple(s+m*j,f,par)
            good[s]=(f,par)
        except AssertionError: pass
    return good
