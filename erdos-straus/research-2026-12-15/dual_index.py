"""Cross-check the transform and the limits of pairing two divisors."""
from math import gcd
from closure_check import divs,witness,cert
from mutual_inverse import inverse_data
from two_search import miss

def dual(p,n):
    a,r=divmod(p,n)
    s=pow(p,-1,n)
    h=(r*s-1)//n
    if not h:return None
    g=gcd(a,h)
    b,j=a//g,h//g
    U=b*s+j
    t=-r%j
    assert g*n*U==p*s-1 and p*j+b==r*U and s<U<p
    assert pow(U,p//2,p)==p-1 if pow(g,p//2,p)==1 else pow(U,p//2,p)==1
    alpha,beta=(-p)%U,(-pow(p,-1,U))%U
    c=(alpha*beta-1)//U
    assert j*alpha==t*U+b and beta==U-s
    assert (t*s+1)%j==0 and c==t+(b-1)*((t*s+1)//j)
    return h,b,j,t,U,c

def paired_control():
    p=12457
    cert(p)
    rows=[]
    for n in range(3,p,4):
        if pow(n,p//2,p)!=p-1:continue
        h,b,j,t,U,c=dual(p,n) or (0,)*6
        if h not in (1,2):continue
        assert j==1 and h*b==p//n and c==b-1
        assert not any((v+1)%b==0 for v in divs(U))
        rows.append((h,n,p%n,pow(p,-1,n)))
    assert len(rows)==5 and {u[0] for u in rows}=={1,2} and miss(p,rows)
    print('combined miss',p,rows)
    print('independent solution',witness(p,1,2,4*2*623-1,1))
    p=1201
    cert(p)
    assert dual(p,543)==(18,1,9,2,94,2)
    assert inverse_data(p,94)[:4]==(21,9,2,13)
    print('negative defect two',p,dual(p,543))

if __name__=='__main__':
    paired_control()
