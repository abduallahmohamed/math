"""Finite checks for the conditional obstruction. Does not assume prime tuple generation."""
from fractions import Fraction
from math import gcd, lcm, prod
from sympy import divisors, factorint, totient, primerange, jacobi_symbol, nextprime, isprime
from sympy.ntheory.modular import crt
from closure_check import cert
from dual import triple, pairs
from shared13 import reach

def small_split(w,primes):
    g=1
    factors=[]
    for l in primes:
        while w%l==0:
            g*=l
            w//=l
            factors.append(l)
    return g,w,factors

def seed_table(m,k,K):
    n=m*60**k
    rows=[]
    for s in divisors(n):
        for a in divisors(s):
            c=s//a
            if gcd(a,c)==1:
                rows.append((a,c,4*s,'F6'))
    for D in divisors(n*n):
        J=prod(int(l)**((e+1)//2) for l,e in factorint(D).items())
        assert J*J%D==0 and n%J==0
        rows.append((1,4*D,4*J,'F1'))
    for q in range(3,K+1,4):
        rows.extend([(1,q,q,'N'),(q,1,q,'M')])
    return rows

def construction(m,k,K):
    rows=seed_table(m,k,K)
    bound=max(101,K,len(rows)+4,max(factorint(60*m)))
    primes=list(primerange(2,bound+1))
    R=max(c for a,c,mod,tag in rows)+1
    R+=(3-R)%4
    T=int(nextprime(max(bound,R+1,max(a*R-c for a,c,mod,tag in rows))))
    d=R+4*T*(1+max(a*T+c for a,c,mod,tag in rows)//(4*T))
    while not isprime(d):
        d+=4*T
    cert(T);cert(d)
    assert d>K and (d-R)%(4*T)==0 and d>T+1
    print('m k K',m,k,K,'forms before deduplication',len(rows)+3,'bound',bound,'R T d',R,T,d)
    classes=set()
    for u in [13,83]:
        for v in [2,3]:
            s=int(crt([3600,7]+primes[4:],[u,v]+[2]*len(primes[4:]))[0])
            p0=s*s
            L=(p0-1)//24
            h=(p0+1)//10
            assert p0==24*L+1==10*h-1
            classes.add(L%210)
            assert gcd(p0*L*h,prod(primes))==1
            stripped=[]
            tests=0
            for a,c,mod,tag in rows:
                g,b,F=small_split(a*p0+c,primes)
                assert g*b==a*p0+c and gcd(b,prod(primes))==1
                if tag in ('N','M'):
                    assert g%4==0 and F[:2]==[2,2] and all(jacobi_symbol(x,mod)==1 for x in F[2:]+[b])
                    assert jacobi_symbol(-p0,mod)==jacobi_symbol(-1,mod)==-1
                else:
                    # Enumerate both possibilities for the stripped prime in a divisor.
                    choices={1}
                    for x in F:
                        choices|={x*y for y in choices}
                    for y in choices:
                        assert (y+p0)%mod and (y*b+p0)%mod
                        tests+=2
                stripped.append((a,c,mod,g,b))
            # M is the step for p itself, not the step for L.
            M=3600*7*prod(primes)*lcm(*(g*mod for a,c,mod,g,b in stripped))
            assert gcd(M,T*d)==1
            z=int(crt([T,d],[(-R-p0)*pow(M,-1,T),(-T-p0)*pow(M,-1,d)])[0])
            p=p0+M*z
            step=M*T*d
            assert p%M==p0%M and p%T==(-R)%T and p%d==(-T)%d
            forms={(step,p),(step//24,(p-1)//24),(step//10,(p+1)//10)}
            for a,c,mod,g,b in stripped:
                slope=a*step//g
                intercept=(a*p+c)//g
                assert slope*g==a*step and intercept*g==a*p+c
                assert slope%mod==0 and intercept%mod==b%mod
                forms.add((slope,intercept))
            assert len(forms)<bound
            for A,B in forms:
                assert gcd(A,B)==1
                assert all(A%l==0 and B%l for l in primes+[T,d])
            for P in [p,p+step]:
                D=(P+d)//(4*T)
                assert 4*T*D==P+d and (P+T)%d==0
                den=triple(P,6,(1,D,d))
                assert min(den)>0 and sum(Fraction(1,x) for x in den)==Fraction(4,P)
            print('L mod 210',L%210,'seed divisor checks',tests,'primitive forms',len(forms),
                  'exact forced witnesses',2)
    assert classes=={47,127,187,197}

def coverage():
    # Direct upper bound from the maximum of (2e+1)^3/l^e for each prime.
    C=Fraction(729,16)*Fraction(125,9)
    for l in [5,7,11,13,17,19,23]:
        C*=Fraction(27,l)
    assert C<178028 and (400000-1)**2>2*C*(400000+1)
    from tempfile import TemporaryDirectory
    from subprocess import run,check_output
    ratio=prod(Fraction(l,l-1) for l in primerange(3,20))
    assert ratio<3 and 2*178028*ratio**3 < 9000000
    assert prod(primerange(3,24))>2*178028*(ratio*Fraction(23,22))**3
    with TemporaryDirectory() as wd:
        run(['cc','-O3','-Wno-nullability-completeness','shared_screen.c','-o',wd+'/screen'],check=True)
        candidates=list(map(int,check_output([wd+'/screen']).split()))
    assert len(candidates)==1320 and max(candidates)==790399
    found=[]
    for q in candidates:
        assert q%4==3
        half=int(totient(q))//2
        F=[int(l) for n in [(q-1)//2,(q+1)//2] for l,e in factorint(n).items()
           if jacobi_symbol(l,q)==1 for _ in range(e)]
        if 3**len(F)<half:continue
        if prod(2*F.count(l)+1 for l in set(F))<half:continue
        if len(reach(q,F))!=half:continue
        H=prod(F)
        full=[g for g in divisors(H) if len({d%q for d in divisors(g*g)})==half]
        minimum=[g for g in full if all(g%v for v in full if v<g)]
        found.append((q,H,minimum))
    assert found==[(3,1,[1]),(7,4,[2]),(11,15,[15]),(15,8,[4]),(23,12,[12]),(31,80,[20]),(35,153,[153]),(71,180,[180]),(111,280,[140])]
    print('maximal shared square coverage',found)
    p=285673441
    cert(p)
    assert p+1==2*457*312553
    for r in [457,312553]:cert(r)
    for q,H,minimum in found:
        g=gcd((p+q)//4,(p*q+1)//4)
        assert H%g==0 and not any(next(pairs(p,q,f),None) for f in (1,2,6))
        print('miss',p,q,'G',g)
    for q in range(3,47,4):
        assert not any(next(pairs(p,q,f),None) for f in (1,2,6))
    assert all(next(pairs(p,47,f),None) for f in (1,2,6))
    print('first full hit 47',triple(p,2,(1,657,47)))

if __name__=='__main__':
    coverage()
    construction(1,1,31)
    construction(7,2,55)
    for p in (73,97):
        cert(p)
        assert p%24==1 and jacobi_symbol(p,3)==1 and jacobi_symbol(p,5)==-1
        assert ((p+3)%20==0 and (p+5)%3==0)==(p==97)
    p=313
    cert(p)
    C,d,j=5,27,17
    assert d==4*C*j-p and p**54<=d**100<=p**60
    assert pow(j,p//2,p)==p-1 and (4*j+1)%d
    assert not any((p+t)%20==0 for t in divisors(p+5))
    print('two-sign controls: 73 misses, 97 hits, 313 misses all d at C=5')
