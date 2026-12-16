"""Which residues at 97 of the exceptional 43 class have a direct first-label rule?"""
from signed_escape43 import D,w
from sympy import divisors,sqrt_mod
from math import gcd
def lifts(r):
    out={}
    for t in divisors(D//32):
        for f in (r*t,t):
            if f%4!=3:continue
            C=gcd((w+f)//4,D//4)
            if f==t:
                c=-f%r
                if c in out:continue
                C*=r
                for h in divisors(C*C):
                    if (w*h+C)%f==0:out[c]=('F',f,C,h);break
                    if (w*w+4*h)%f==0:out[c]=('Y',f,C,h);break
            else:
                for h in divisors(C*C):
                    if (w*h+C)%t==0:
                        c=-C*pow(h,-1,r)%r
                        out.setdefault(c,('F',f,C,h))
                    if (w*w+4*h)%t==0:
                        for c in sqrt_mod(-4*h,r,all_roots=True):
                            out.setdefault(c,('Y',f,C,h))
    return out

def supplement(r,out):
    from sympy import factorint
    from math import isqrt
    primes=list(factorint(D))
    for t in divisors(D//4):
        if len(out)==r-1:break
        F=-w%(4*t)
        Q=-pow(w,-1,4*t)%(4*t)
        T=r*t
        if Q<=T+1:
            # Only coprime splits. A part of one side must be small
            # since a*r+b >= Q.
            parts=[1]
            for l in primes:
                if t%l:continue
                u=l
                while t%(u*l)==0:u*=l
                parts+=[z*u for z in parts]
            for a in parts:
                b=t//a
                s=a*r+b
                if s<Q:continue
                j=-w*s%(4*t)
                for k in range(j or 4*t,s//Q+1,4*t):
                    if s%k:continue
                    q=s//k
                    if q%r and (w*q+1)%(4*t)==0:
                        c=-pow(q,-1,r)%r
                        out.setdefault(c,('Q',q,T,b))
        lim=4*T*T//(min(F,Q)**2-1)
        gs=[1]
        for l in primes+[r]:
            if T%l==0:gs+=[l*j for j in gs if l*j<=lim]
        for g in gs:
            H=T*T//g
            for direct,base in [(True,F),(False,Q)]:
                for x in range(base,isqrt(4*H+1)+1,4*t):
                    if (4*H+1)%x:continue
                    d=x if direct else (4*H+1)//x
                    c=-d%r
                    out.setdefault(c,('H',d,T,H))
    return out


if __name__=='__main__':
    from signed_escape import use
    r=97
    v=lifts(r)
    print('First-label classes',len(v),'including',v[73],flush=True)
    supplement(r,v)
    print('Total',len(v),'remaining',sorted(set(range(1,r))-v.keys()))
    for c,rule in sorted(v.items()):
        z=w+D*((c-w)*pow(D,-1,r)%r)
        assert z%r==c
        # Check the divisibilities on the entire period.
        kind,x,T,h=rule
        P=r*D
        if kind in ('F','Y'):
            assert P%(4*T*x)==0 and (z+x)%(4*T)==0 and T*T%h==0
            assert ((z*h+T) if kind=='F' else (z*z+4*h))%x==0
        if kind=='Q':
            assert P%(4*T)==0 and (z*x+1)%(4*T)==0 and T%h==0 and (h+T//h)%x==0
        if kind=='H':
            assert P%(4*T)==0 and (z+x)%(4*T)==0 and T*T%h==0 and (4*h+1)%x==0
        use(z,rule)
        print(c,rule)
