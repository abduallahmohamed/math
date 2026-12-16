"""Sharp congruence obstruction, two F6 solutions, and exact minima at fixed modulus."""
from math import gcd, isqrt
from sympy import isprime
from square_pair import reconstruct
from offset import canonical, dataset, divisors

def bound_check():
    # Directly enumerate ratios of small coprime odd integers for each even h.
    count = 0
    for h in [*range(2, 258, 2), 512, 1024]:
        m = 4*h
        L = 1 if h == 2 else h//2 + (1 if h%4 == 0 else 2)
        units = [v for v in range(1, h, 2) if gcd(v,h)==1]
        squares = {v*v%m for v in units}
        heights = {}
        for j in units:
            if j > L: break
            inv = pow(j*j,-1,m)
            for i in units:
                if i > L: break
                if gcd(i,j)>1: continue
                r = i*i*inv%m
                heights[r] = min(heights.get(r,h),max(i,j))
        assert heights.keys()==squares
        if h>=4 and h & (h-1)==0:
            assert heights[2*h+1]==L and heights[1]==1
        count += len(squares)
    print('even h through 256 plus 512,1024: unit square classes',count)

def examples():
    assert isprime(149) and pow(90,74,149)==148 and pow(12,9,19)==18
    for n in range(2,23,2):
        h = 2**n
        R,q,w = 5*h-3,2*h-1,10*h-1
        m = 4*h*R
        assert q*w==m+1 and gcd(m,76)==4 and gcd(m,24)==8
        p = next(u*m-q for u in range(2,100000)
                 if (u*m-q)%24==1 and (u*m-q)%76==69 and isprime(u*m-q))
        assert m<p<2**64 and p%(4*h)==2*h+1
        i,j = h//2+1,h//2-1
        a,b = i*i,j*j
        assert gcd(i,q)==gcd(j,w)==gcd(b*p-a,R)==1
        z,k = (b*q+a)//(4*h),(a*w+b)//(4*h)
        t = b*z+a*k
        assert 4*h*t==b*b*q+a*a*w+2*a*b and 32*t>=q*h**3
        assert (1,h*R,q) in reconstruct(p,a,b,1,R,t,h*z*z)
        assert (1,19,7) in reconstruct(p,1,1,1,19,5,4)
        print('n p large_height t small_height t',n,p,i,t,1,5)

def minima(p,B,D,q):
    # The canonical construction supplies upper bounds for both separate minima.
    a0,c0,d0,t0,_ = canonical(p,B,D,q)
    w = (4*B*B*D+1)//q
    assert q*w==4*B*B*D+1
    by_split = {}
    for R in map(int,divisors(B*D)):
        if R%(c0*d0) or R%2==0: continue
        h = B*D//R
        if gcd(R,h)>1: continue
        c,d = gcd(R,B),gcd(R,D)
        assert c*d==R
        x = B//c
        # Cover every competitor of height <= sqrt(a0) OR t <= t0.
        J = max(isqrt(a0),isqrt(isqrt(4*x*h*t0//min(q,w))))
        raw, feasible = [],[]
        for j in range(1,J+1,2):
            b = j*j
            for i in range(1,J+1,2):
                a = i*i
                if gcd(i,j)>1 or (b*p-a)%(4*h): continue
                raw.append(max(i,j))
                if gcd(i,q)*gcd(j,w)*gcd(R,b*p-a)!=1: continue
                t, rem = divmod(b*b*q+a*a*w+2*a*b,4*x*h)
                assert rem==0
                feasible.append((max(i,j),t,i,j))
        if not feasible: continue
        low = min(feasible)
        cheap = min(feasible,key=lambda r:r[1])
        for _,t,i,j in {low,cheap}:
            a,b = i*i,j*j
            z = (b*q+a)//(4*h)
            e = (D//d)*z*z
            assert (B,D,q) in reconstruct(p,a,b,c,d,t,e)
        by_split[R] = (min(raw),low[0],cheap[1],h)
    raw,H,T,h = by_split[c0*d0]
    assert H<=isqrt(a0) and T<=t0
    return raw,H,T,h,min(v[1] for v in by_split.values()),min(v[2] for v in by_split.values())

def saved():
    with open('big.check') as f: P = [int(line.split()[0]) for line in f]
    S = dataset(P,5000)
    rows,groups = [],[]
    for p,L in sorted(S.items()):
        choices = []
        for B,D,q in sorted(L,key=lambda v:(v[0]*v[1],v)):
            raw,H,T,h,best,cheap = minima(p,B,D,q)
            rows.append((raw,H,T,h,best,cheap,p,B,D,q))
            choices.append((best,cheap,4*B*D,B,D,q))
        first = [v for v in choices if v[2]==choices[0][2]]
        groups.append((min(v[0] for v in first),min(v[1] for v in first),
                       min(v[0] for v in choices),min(v[1] for v in choices),p,choices))
    assert len(P)==333 and len(S)==262 and len(rows)==615
    print('saved primes, with F6, witnesses',len(P),len(S),len(rows))
    print('canonical raw > sqrt(h), height raised by filters, split helps height, split helps t',
          sum(r*r>h for r,H,T,h,*_ in rows),sum(r<H for r,H,*_ in rows),
          sum(H>b for r,H,T,h,b,*_ in rows),sum(T>t for r,H,T,h,b,t,*_ in rows))
    print('larger modulus improves best height, improves best t',
          sum(H>b for H,T,b,t,*_ in groups),sum(T>t for H,T,b,t,*_ in groups))
    print('minimum modulus vs any modulus (through 5000) height<=9, t<=55',
          *[sum(v[col]<=lim for v in groups) for col,lim in enumerate((9,55,9,55))])
    print('worst minimum height',max(groups,key=lambda v:v[2]))
    print('largest height drop',max(groups,key=lambda v:v[0]-v[2]))
    print('worst minimum t',max(groups,key=lambda v:v[3]))
    assert any(H>b for H,T,b,t,*_ in groups) and any(H==b for H,T,b,t,*_ in groups)

if __name__=='__main__':
    bound_check()
    examples()
    saved()
