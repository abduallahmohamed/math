"""Fixed-path exit certificates. Run with assertions enabled."""
from math import gcd
from monotone_seed import cert, divs, ff, info, check, targets, step
from initial_sweep import path


def residues(n, q):
    return {d % q for d in divs(n)}


def mul(A, B, q):
    return {a*b % q for a in A for b in B}


def lower(A, B, q):
    def signed(T):
        return T | {-t % q for t in T}
    return min(len(A)+len(B)-1, len(signed(A))+len(signed(B))-2)


def graph(p, q, r):
    cert(p)
    cert(r)
    n = (p+q)//4
    assert q%4 == 3 and 0 < q < p and n%r == 0 and pow(r,p//2,p)==p-1
    u = n//r
    S = {-p % q, -p*r % q}
    S |= {pow(x,-1,q) for x in S}
    D = residues(u,q)
    Z = mul(S,D,q)
    K = [k for k in divs(r*u*u) if (4*r*k+1)%q == 0]
    assert bool(K)==bool(D & Z)
    for k in K:
        check(p,q,(4*r*k+1)//q)
    return u,S,D,Z,K


def safe(p,q,r):
    cert(q)
    cert((q-1)//2)
    u,S,D,Z,K=graph(p,q,r)
    odd, square, length = S, mul(S,S,q), 1
    while 1 not in odd:
        odd = mul(odd,square,q)
        length += 2
        assert length <= q
    scores = []
    for w in divs(u):
        X,Y=residues(w,q),residues(u//w,q)
        B=mul(S,X,q)
        scores.append((w,lower(X,Y,q),lower(B,Y,q)))
    best=max(x+y for _,x,y in scores)
    cap=(q-1)*(length-1)//(2*length)
    print('p q r u, neighbor set, sizes, odd length, cap, best sum',
          p,q,r,u,sorted(S),len(D),len(Z),length,cap,best)
    return scores,cap,K


def fixed_path():
    p=241
    states=path(p)
    assert (279 in {x for x,y in states})
    count=0
    for u in range(9,4,-1):
        q=52*u-p
        v,S,D,Z,K=graph(p,q,13)
        assert u==v and not K
        count+=len(divs(13*u*u))
    assert count==54 and graph(p,7,31)[-1]==[4]
    print('241 failed r=13 choices',count,'alternative',check(p,7,71))
    p,q,r=8377,23,5
    scores,cap,K=safe(p,q,r)
    assert (3,10,16) in scores and 18**3*21**4%q==1 and cap==9
    assert K==[8,100,560,882,7000,11025]
    x,y=next(row for row in path(p) if row[0]==q+8*r)
    prev=step(p,(x,y),r,1)
    t,rem=divmod(prev[1]-7,4*r)
    assert not rem and step(p,prev,r,t)==(23,7)
    print('path', (x,y),prev,'slope',t,'exit',check(p,q,7))
    p=2689
    R={(d,r) for d,q in targets(p) if d<p and ff(d)==[d] and
       ff((d-1)//2)==[(d-1)//2] for r in ff(info(p,d,q)[4]) if pow(r,p//2,p)==p-1}
    assert R=={(23,113),(47,19)}
    for d,r in sorted(R):
        scores,cap,K=safe(p,d,r)
        assert K and all(x+y<=d-1 and x<=cap for _,x,y in scores)


def overlap(p,q,pairs):
    cert(p)
    n=(p+q)//4
    D=residues(n,q)
    h=sum(gcd(x,q)==1 for x in range(1,q))//2
    U=set()
    for a,b in pairs:
        assert n%(a*b)==0 and (a+p*p*b)%q==0
        U.update(b*x for x in divs(n//(a*b)))
    V={n//x for x in U}
    bound=len(U)-(len(divs(n))-len(D)+max(0,len(U&V)-1))//2
    I=lambda j: len({x for x in D if (-pow(p,j,q)*x)%q in D})
    assert bound<=len({x%q for x in U})<=I(2)
    assert bool(I(0) or I(1))==(p==11161)
    assert (bound>h-len(D)) if p==11161 else (bound==h-len(D))
    print('joint starts',p,q,len(U),len(U&V),bound,h-len(D),I(0),I(1))


def odd_controls():
    for p,q,s in [(5281,31,3),(8641,63,3),(11953,35,5)]:
        cert(p)
        D=residues((p+q)//4,q)
        m=len(D)
        h=sum(gcd(x,q)==1 for x in range(1,q))//2
        assert not D & {-p*x%q for x in D}
        far=len({x for x in D if pow(-p,s,q)*x%q in D})
        assert far==(s-1)*(h-m)
        print('sharp odd case',p,q,s,m,far)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    fixed_path()
    overlap(11161,71,[(1,117),(8,13),(104,27)])
    overlap(4801,63,[(1,608),(2,19)])
    odd_controls()
