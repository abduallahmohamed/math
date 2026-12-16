"""Construct ordinary one-step exits from the first nonsquare in a local square pattern."""
from math import gcd, lcm
from sympy import divisors, isprime, primerange, factorint
from monotone_seed import info, step, check

def residue(L):
    b=L & -L
    p=9*pow(25,-1,b)%b
    return p+b*((1-4*p)*pow(4*b,-1,L//b)%(L//b))

def rules(q):
    L=lcm(24,*range(2,q))
    p=residue(L)
    assert p%24==1
    ns={x for x in range(1,q) if pow(x,q//2,q)==q-1}
    roots={c:p+L*((c-p)*pow(L,-1,q)%q) for c in ns}
    out={}
    # Fixed f, with H=hN/C or N²/h.
    for t in divisors(L//(L & -L)):
        f=t*q
        if f%4!=3:continue
        C=gcd((p+f)//4,L//4)
        for h in divisors(C*C):
            if (p*h+C)%t==0:
                c=-C*pow(h,-1,q)%q
                if c in ns:out.setdefault(c,('F',f,C,h))
            if (p*p+4*h)%t==0:
                for c in ns-out.keys():
                    if (c*c+4*h)%q==0:out.setdefault(c,('Y',f,C,h))
        if len(out)==len(ns):break
    # Fixed Q or fixed H. Only q to the first power in the period.
    for t in divisors(L//4):
        if len(out)==len(ns):break
        for c in ns-out.keys():
            w=roots[c]
            T=q*t
            f=-w%(4*T)
            Q=-pow(w,-1,4*T)%(4*T)
            if Q<=T+1:
                for a in divisors(T):
                    if (a+T//a)%Q==0:
                        out[c]=('Q',Q,T,a)
                        break
            if c in out:continue
            for g in divisors(t):
                H=T*T//(q*g)
                if (4*H+1)%f==0 or (4*H+1)%Q==0:
                    d=f if (4*H+1)%f==0 else (4*H+1)//Q
                    out[c]=('H',d,T,H)
                    break
    # f can avoid q if q divides N instead.
    for c in ns-out.keys():
        w=roots[c]
        for f in divisors(L//(L & -L)):
            if f%4!=3 or (w+f)%q:continue
            C=gcd((w+f)//4,L*q//4)
            for h in divisors(C*C):
                if (w*h+C)%f==0:
                    out[c]=('F',f,C,h)
                    break
                if (w*w+4*h)%f==0:
                    out[c]=('Y',f,C,h)
                    break
            if c in out:break
    return L*q,roots,out

def use(p,rule):
    code,d,C,h=rule
    if code=='Q':
        Q=d
        m=(p*Q+1)//4
        assert m%C==0 and C%h==0 and (h+C//h)%Q==0
        H=h*h*(m//C)
        d=(4*H+1)//Q
    else:
        n=(p+d)//4
        assert n%C==0 and C*C%h==0
        H={'H':h,'F':h*(n//C),'Y':n*n//h}[code]
        Q=(4*H+1)//d
    assert d*Q==4*H+1
    r=min(factorint(H))
    seed=(d+4*r,Q+4*r)
    assert step(p,seed,r,1)==(d,Q)
    check(p,d,Q)
    return seed,info(p,*seed)[3],r,(d,Q)

if __name__=='__main__':
    for q in primerange(5,48):
        D,roots,out=rules(q)
        print('q, period, uncovered',q,D,sorted(roots.keys()-out.keys()),flush=True)
        for c,rule in sorted(out.items()):
            p=roots[c]
            while not isprime(p):p+=D
            for val in (p,p+D,p+2*D):
                use(val,rule)
            print(c,rule,p,use(p,rule))
        if len(roots)!=len(out):break
