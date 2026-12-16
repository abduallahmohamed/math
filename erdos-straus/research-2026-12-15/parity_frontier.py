"""Edge tests on the first label with negative character."""
from math import gcd
from sympy import primerange,factorint,legendre_symbol,isprime
from retained_prime import divs,nu,cert
from inherited_pair import M,miss

def edges(v,F):
    for d in range(3,F+1,4):
        for q in range(3,F+1,4):
            D=(d*q-1)//4
            for r in factorint(D):
                if r<v or (r<F and r%4==3) or legendre_symbol(-d,r)!=-1:continue
                # Forced factors of both shifted numbers
                def feasible(t,a):
                    B=gcd((t+1)//4,6)*r**a
                    return all((4*h+1)%t for h in divs(B*B))
                if feasible(d,1) and feasible(q,1):
                    yield d,q,r,feasible(d,2),feasible(q,2)

def frontier(v,F):
    E=list(edges(v,F))
    V={('N',F)}
    for _ in range(len(E)):
        for d,q,r,a,b in E:
            if ('N',d) in V or ('M',q) in V:
                V|={('N',d),('M',q)}
    return [e for e in E if ('N',e[0]) in V]

if __name__=='__main__':
    for v in primerange(5,48):
        for F in range(v, min(3*v,51)+1):
            if F%4!=3 or (F!=v and v%4==3) or (F!=3*v and not isprime(F)):continue
            E=frontier(v,F)
            if E:print(v,F,E)

def instance(p):
    cert(p)
    v=nu(p)
    F=next(q for q in range(3,3*v+1,4) if pow(q,p//2,p)==p-1)
    assert all(miss(p,q) and all((4*h+1)%q for h in divs(((p+q)//4)**2)) for q in range(3,F+1,4))
    R={}
    for q in range(3,F+1,4):
        for side,W in [('N',(p+q)//4),('M',M(p,q))]:
            S={r:a for r,a in factorint(W).items() if pow(r,p//2,p)==p-1}
            if S:R[side,q]=S
    links={x:{r for r,a in S.items() if a%2} for x,S in R.items()}
    part={('N',F)}
    for _ in links:
        U=set().union(*(links[x] for x in part))
        part.update(y for y in links if links[y]&U)
    boundary={r for x in part for r in links[x] if sum(r in S for S in links.values())==1}
    assert len(boundary)%2==1
    print('p v F component boundary',p,v,F,[(x,R[x]) for x in sorted(part)],sorted(boundary))
    for r in sorted(boundary):
        hits=[(4*r*u-p,h) for u in range(p//(4*r)+1,p//(2*r)+1)
              for h in divs(u*u) if (4*r*h+1)%(4*r*u-p)==0]
        print('r, strong hits',r,len(hits))
    return boundary

if __name__=='__main__':
    for v in (17,29,37,41,47):
        assert not frontier(v,47)
    assert instance(118801)=={8377}
    assert instance(2521)=={211}
    assert instance(6541736041)=={3839047}

def first_two(p):
    cert(p)
    v=nu(p)
    f=next(a for a in range(3,3*v+1,4) if pow(a,p//2,p)==p-1)
    if not all(miss(p,q) and all((4*h+1)%q for h in divs(((p+q)//4)**2)) for q in range(3,f+1,4)):return
    R=[r for r,a in factorint((p+f)//4).items() if a%2 and pow(r,p//2,p)==p-1]
    if len(R)!=1 or R[0]**2<=p:return
    r=R[0]; b=pow(f,-1,4*r)
    if b<=f:return
    u=(p+f)//(4*r)
    c=(f*b-1)//(4*r)
    m=M(p,b)//r
    assert f*m==p*c+u and 0<m<p
    out=[]
    for j in range(2):
        q=b+4*j*r
        a=m+p*j
        assert M(p,q)==a*r and pow(a,p//2,p)==p-1
        out.append((q,miss(p,q),factorint(a),[t for t in factorint(a) if t<r and pow(t,p//2,p)==p-1]))
    return (p,f,r,u,c,out)

if __name__=='__main__':
    for p in (60601,2521,6541736041):
        print('first two',first_two(p))
    count=0
    for p in range(73,500000,24):
        if not isprime(p):continue
        row=first_two(p)
        if not row:continue
        count+=1
        if all(no and not small for q,no,factors,small in row[-1]):
            print('two labels fail',row)
            break
    else: print('eligible controls under 500000',count)

def reduction(p):
    R=(p+11)//12
    assert p==12*R-11 and p%24==1
    assert pow(R,p//2,p)==p-1 and R%11 in (2,6)
    c=4 if R%11==2 else 5
    Q=(4*R*c+1)//11+4*R*(c==4)
    a=18 if c==4 else 8
    U=(5*p+1)//66 if c==4 else (5*p+3)//88
    assert M(p,Q)==R*a*U and 0<U<R and pow(U,p//2,p)==p-1
    return R,c,Q,U

if __name__=='__main__':
    for p in (2521,60601):
        print('reduction',p,reduction(p))
    for p in range(73,200000,24):
        if isprime(p) and nu(p)==11 and p%11==6 and all((4*h+1)%11 for h in divs(((p+11)//4)**2)):
            print('other branch',p,reduction(p))
            break
