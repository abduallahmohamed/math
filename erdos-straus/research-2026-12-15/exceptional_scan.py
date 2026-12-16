"""Complete exceptional-label test on one five-miss prime. No size bound assumed."""
from closure_check import divs, five, cert, witness
from positive_return import parents
from shared13 import pairs,triple
from sympy import integer_nthroot

def labels(p):
    # a*r*s = p+a < 2p. Partition by the first small coordinate.
    K=int(integer_nthroot(2*p,3)[0])
    for r in range(2,K+1,4):
        for n in divs(p-r):
            s,e=divmod(n+1,r)
            if not e and s%4==2 and n>r:
                yield r,s
    for s in range(2,K+1,4):
        for n in divs(p*s-1):
            r,e=divmod(n+1,s)
            if not e and r>K and r%4==2 and n<p:
                yield r,s
    for a in range(1,K+1,2):
        for r in divs(p+a):
            if r<=K or r%4!=2:continue
            s,e=divmod((p+a)//r-1,a)
            if not e and s>K and s%4==2:
                yield r,s

def scan(p,show=False):
    rows=list(labels(p))
    assert len(set(rows))==len(rows)
    count=[0,0,0,0]
    hits=[]
    for r,s in rows:
        n=r*s-1
        assert n<p and p%n==r and pow(p,-1,n)==s and pow(n,p//2,p)==p-1
        for A,C in sorted(set(parents(r,s))):
            count[0]+=1
            for d in divs(p*A+C):
                count[1]+=1
                count[2]+=int(d%n==0)
                count[3]+=int(d%n==0 and d>n)
                for f in (1,2):
                    if (d+(1 if f==1 else p))%(4*A*C):continue
                    witness(p,A if f==2 else C,C if f==2 else A,d,f)
                    hits.append((n,A,C,d,f))
    if show:
        print('p, cube threshold, labels',p,integer_nthroot(2*p,3)[0],len(rows))
        print('r,s',rows)
        print('distinct parents per label summed, divisor tests, multiples, proper multiples',count)
        print('all hits',hits)
    return hits

def second_labels(p):
    # Independent enumeration. Small n directly, large n by the smaller residue.
    from math import isqrt
    B=1500
    found=set()
    for n in range(3,p//(B+1)+1,8):
        r=p%n
        if r%4==2 and (n+1)%r==0:
            found.add((r,(n+1)//r))
    for a in range(1,B+1,2):
        for u in range(2,isqrt(p//a+1)+1,4):
            # u=r gives s from (p+a)/r. u=s gives r from (p+a)/(as+1).
            if (p+a-u)%(a*u)==0:
                s=(p+a-u)//(a*u)
                if s%4==2:found.add((u,s))
            r,e=divmod(p+a,a*u+1)
            if not e and r%4==2:found.add((r,u))
    return found

def splits(p):
    five(p)
    R=set(labels(p))
    assert R==second_labels(p)
    W={w for r,s in R for w in [r*s-1]+[A*C for A,C in parents(r,s)]}
    hits=[]
    count=trials=0
    for w in sorted(W):
        for A in divs(w):
            C=w//A
            count+=1
            for d in divs(p*A+C):
                trials+=1
                for f in (1,2):
                    if (d+(1 if f==1 else p))%(4*w):continue
                    witness(p,A if f==2 else C,C if f==2 else A,d,f)
                    hits.append((w,A,C,d,f))
    print('all splits: p, labels, products, ordered pairs, divisors',p,len(R),len(W),count,trials)
    print('hits (w,A,C,d,f), F1 reverses A,C',hits)
    return hits

if __name__=='__main__':
    for p in (73,241,1321,25321,71809):
        cert(p)
        direct={(p%n,pow(p,-1,n)) for n in range(2,p) if (p%n)%4==2 and
                pow(p,-1,n)%4==2 and (p%n)*pow(p,-1,n)==n+1}
        assert set(labels(p))==direct
    assert (59,5,9,59,2) in scan(25321)
    assert (59,1,53,59,2) in scan(71809)
    print('Five complete small comparisons and two positive controls passed')
    p=169807029841
    five(p)
    hits=scan(p,True)
    assert not any(d%n==0 for n,A,C,d,f in hits)
    assert (2,41701137,1813093,509) in pairs(p,23,1)
    print('independent solution at 23',triple(p,1,(2,41701137,23)))

    assert splits(p)==[(65,5,13,28879,2),(65,5,13,1633319,1),
                       (285,5,57,104879,1),(285,57,5,59,2)]
    p=240410682961
    assert not splits(p)
    assert (113,265941021,11562658,2) in pairs(p,23,1)
    print('independent solution at 23',triple(p,1,(113,265941021,23)))
