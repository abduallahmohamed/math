"""Complete small-orientation controls for the parity split."""
from math import gcd,prod,isqrt
from closure_check import cert,divs,ff
from monotone_seed import targets,info,step,check

def rows(p):
    cert(p)
    out=[]
    full=targets(p)
    for f,Q in full:
        n,m,h,e,g=info(p,f,Q)
        assert not e
        A,B,C,D=h//g,m//g,n//g,g*g//h
        assert (m%2==0)==(Q%8==7)==((A*C*D)%2==1 or (B*C*D)%2==1 or D%2==0)
        if f>=p:continue
        F=4*B*C*D-p
        assert (F,Q) in full
        assert f<p<F and A<B
        out.append((f,Q,m,A,B,C,D))
        if m%2:
            assert A%2 and B%2 and D%2 and not C%2
            for t in set(ff(D)):
                assert f+4*t<p<F-4*t
                assert (F-f)//(4*t)==(B-A)*C*(D//t)
                assert step(p,(f+4*t,Q+4*t),t,1)==(f,Q)
    print('p,f Q M A B C D',p,out)
    return out

def diagonal(p):
    assert not any(l%4==3 for l in ff(p+1))
    examples=[]
    for a in range(1,isqrt((p+1)//2)+1,2):
        b=isqrt(p+1-a*a)
        if a*a+b*b!=p+1 or gcd(a,b)!=1:continue
        f=2*a*b+1
        n=(p+f)//4
        assert n==((a+b)//2)**2
        assert all((4*h+1)%f for h in divs(n*n))
        examples.append((a,b,f,n))
    assert examples
    print('diagonal misses',p,examples)

if __name__=='__main__':
    X=rows(193)
    assert all(A*C*D%2==B*C*D%2==0 for _,_,_,A,B,C,D in X)
    assert any(D%2==0 for *_,D in X)
    Y=rows(241)
    assert all(D%2 for *_,D in Y)
    assert any(A*C*D%2 or B*C*D%2 for _,_,_,A,B,C,D in Y)
    Z=rows(2521)
    even={m for f,Q,m,*_ in Z if not m%2}
    odd={m for f,Q,m,*_ in Z if m%2}
    assert odd and even=={9454} and gcd(prod(even),prod(odd))==1
    assert all(Q>=4*(m&-m) and f>=4*(info(2521,f,Q)[0]&-info(2521,f,Q)[0])
               for f,Q,m,*_ in Z if m%2==0)
    print('odd/even M factors',[(m,ff(m)) for m in sorted(odd|even)])
    # p+1 having a factor 3 mod 4 suffices for Q=7 mod 8.
    f=7
    Q=(97+1)//f+1
    assert Q%8==7
    check(97,f,Q)
    diagonal(73)
    diagonal(2521)
