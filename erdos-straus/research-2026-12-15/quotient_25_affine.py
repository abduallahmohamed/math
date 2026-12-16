"""All nonconstant affine pairs on an entire progression, positive from n=0."""
from quotient_25_uniform import data,factor,ff,gcd
from closure_check import divs

def ratios(s):
    P=ff(s)
    primes=sorted(set(P))
    def walk(i,a,b):
        if i==len(primes):
            yield a,b
            return
        x=primes[i]
        yield from walk(i+1,a,b)
        for e in range(1,P.count(x)+1):
            yield from walk(i+1,a*x**e,b)
            yield from walk(i+1,a,b*x**e)
    yield from walk(0,1,1)

def affine(p,S):
    s=S//4
    assert p>0 and S>0 and gcd(p,S)==1 and S==4*s and p%4==1
    # Fixed d. Q=(a(p+d)/b+1)/d and d|s/b.
    for d in divs(s):
        if d%4!=3:continue
        for a,b in ratios(gcd((p+d)//4,s)):
            if s%(b*d)==0 and (a*p+b)%d==0:
                yield d,0,(a*((p+d)//b)+1)//d,4*a*s//(b*d)
    # Fixed Q. d=(a(Qp+1)/b+1)/Q and Q|a+b.
    for a,b in ratios(s):
        Q=-pow(p,-1,4*a*b)%(4*a*b)
        if (a+b)%Q==0:
            yield (a*((Q*p+1)//b)+1)//Q,4*a*s//b,Q,0

def check(p,S):
    hits=sorted(set(affine(p,S)))
    for d,x,Q,y in hits:
        assert d%4==Q%4==3 and x%4==y%4==0 and (x==0)!=(y==0)
        for n in (0,1,2,17):
            D=d+x*n
            H=(D*(Q+y*n)-1)//4
            assert ((p+S*n+D)//4)**2%H==0
    return hits

if __name__=='__main__':
    print('controls',check(45,92))
    assert (23,0,3,4) in check(45,92)
    for third in [False,True]:
        for i,(y,p,k) in enumerate(data[third]):
            S=39*factor(i,third)*2340800//2
            H=check(p%S,S)
            print(int(third),i,len(H),H[:3],flush=True)
            assert len(H)==int(i==1)
            if H:assert H[0][0]==175 and H[0][1]==0
    assert (3,4,3,0) in check(5,8)
    from pathlib import Path
    starts=list(map(int,Path('paired_starts.txt').read_text().split()))
    stride=82162080
    assert len(set(starts))==len(starts)==11 and stride%416==stride%7==stride%3==0
    for t in starts:
        assert t%416==241 and t%3==t%7==1 and t%5==1
        for v in range(1,25,5):
            p=next(t+n*stride for n in range(5) if (t+n*stride)%25==v)
            S=stride*5
            rows=check(p,S)
            assert bool(rows)==(v in (6,11,21))
            if v==21:
                assert rows==[(175,0,(p+279)//18200,S//18200)]
                assert p%72800==54321 and (p+175)%416==0 and (p+104)%175==0
            print('start,lift,fixed d or negated fixed Q',t,v,[d if x==0 else -Q for d,x,Q,y in rows])
