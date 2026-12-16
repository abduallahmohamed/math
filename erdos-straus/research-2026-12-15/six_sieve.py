"""Exhaustive rational formulas on reduced progressions of step 4,324,320."""
from math import gcd,lcm
from functools import lru_cache
from sympy import divisors,sqrt_mod,isprime,legendre_symbol
from frontier import triple
from families import entries
from collections import Counter
from pathlib import Path
from dual import pairs
from fractions import Fraction

@lru_cache(None)
def ds(n):return tuple(map(int,divisors(n)))

def both(x,m,y,n):
    return x+m*((y-x)*pow(m,-1,n)%n)

def formulas(L,limit):
    for d in ds(L):
        if d>limit:break
        if d%4!=3:continue
        w=(d+1)//4
        for C in ds(w):
            inv=pow(C,-1,d)
            for A in ds(w//C):
                yield d,-A*inv%d,('F1d',A,C,w//(A*C),d)
    for N in ds(L//4):
        m=4*N
        if m>limit:break
        for A in ds(N):
            B=N//A
            if A>B:break
            for Q in ds(A+B):
                if Q%4==3 and gcd(m,Q)==1:
                    yield m,-Q%m,('F1v',A,B,Q)
                    yield m,-pow(Q,-1,m)%m,('F2v',A,B,Q)
        for A in ds(N):
            D=N//A
            c=4*N*A
            for d in ds(1+c):
                if d%4==3:
                    yield m,-d%m,('F2A',A,D,d)
        for d in ds(L//m):
            if m*d>limit:break
            if d%4!=3 or gcd(d,m)>1:continue
            for X in ds(N):
                D=N//X
                c=4*N*X
                yield m*d,both(-d%m,m,-D*pow(X,-1,d)%d,d),('F2d',X,D,d)
                yield m*d,both(-d%m,m,-c%d,d),('F1Q',X,D,d)
                for z in sqrt_mod(-c,d,all_roots=True):
                    yield m*d,both(-d%m,m,z,d),('F2C',X,D,d)

L=4324320
FAMILY={'F1v':1,'F2v':2,'F1d':3,'F1Q':4,'F2d':5,'F2A':6,'F2C':7}

def progression(m,r):
    step=lcm(m,24)
    start=next(x for x in range(r,r+step,m) if x%24==1)
    return range(start,L,step)

def menu():
    # Every tested modulus divides the step. No separate search cutoff.
    classes={x for x in range(1,L,24) if gcd(x,L)==1}
    recipes={}
    for m,r,w in formulas(L,L):
        if gcd(m,r)!=1 or (r-1)%gcd(m,24):continue
        assert L%m==0 and 0<=r<m
        recipes.setdefault((m,r),(FAMILY[w[0]],w[1:4]))
    left=classes.copy()
    used=[]
    for (m,r),(f,params) in sorted(recipes.items()):
        hits=left.intersection(progression(m,r))
        if not hits:continue
        for x in hits:triple(x,f,params)
        used.append((m,r,f,*params,len(hits)))
        left.difference_update(hits)
    # Separate original generator, directly enumerating square roots and constants.
    reference=classes.copy()
    for m in ds(L):
        for r,f,params in entries(m):
            if f==0 or gcd(r,m)!=1 or (r-1)%gcd(m,24):continue
            for x in progression(m,r):
                if x in reference:
                    triple(x+L,f,params)
                    reference.remove(x)
    assert reference==left
    assert len(classes)==103680 and len(left)==6512
    squares={x*x%L for x in range(1,L//2,2) if gcd(x,L)==1}
    assert len(squares)==6480 and squares<=left
    extra=left-squares
    assert len(extra)==32 and Counter(x%11 for x in extra)=={2:18,6:9,9:5}
    print('classes, formulas used, covered, uncovered, squares, other',len(classes),len(used),len(classes-left),len(left),len(squares),len(extra))
    print('nonsquare residuals (mod 11, mod 13, count)',sorted(Counter((x%11,x%13) for x in extra).items()))
    assert all(x%5==1 for x in extra)
    for x in extra:
        assert next(q for q in (5,7,11,13) if legendre_symbol(x,q)==-1)==(13 if x%11==9 else 11)
        if x%11==9:
            assert (x+19)%260==(11*x+1)%156==0
            assert 55*((x+19)//260)-3*((11*x+1)//156)==4
    assert all(x%27==1 for x in extra if x%11==6)
    assert all(x%32==17 and x%13==7 for x in extra if x%11==9)
    assert len(used)==70 and sum(row[-1] for row in used)==97168
    print('6 mod 11, input classes, misses',sum(x%11==6 for x in classes),sorted(x for x in left if x%11==6))
    return used,extra

def csv_text(used,extra):
    def table(head,data):
        return head+'\n'+''.join(','.join(map(str,row))+'\n' for row in data)
    return {
        'six_menu.csv':table('modulus,residue,repository_family,first,second,third,new_classes',used),
        'six_exceptions.csv':table('residue,mod32,mod27,mod5,mod7,mod11,mod13',
            [(x,x%32,x%27,x%5,x%7,x%11,x%13) for x in sorted(extra)])}

def path_examples():
    for p in [3361,29761,49296900241,101424415681]:
        assert p%24==1 and p%11==6 and p%5==1
        u,v=(p+4)//5,(p+16)//11
        assert all(isprime(x) for x in (p,u,v)) and u%4==1
        edges={(r,s) for r in (5,u) for s in (11,v) if legendre_symbol(s,r)==-1}
        assert edges=={(5,v),(u,v),(u,11)}
        if p%9==4:
            B=(v-1)//9
            assert 4*5*5*B==p+B+5 and p%792==193
        elif p%9==7:
            D=(p+11)//36
            B=(9*p+1)//11
            assert 4*9*B*D==p*(9+B)+1
        else:
            assert p%27==1 and isprime((p+8)//9)
            assert not any(any(pairs(p,q,f)) for q in (3,7,11) for f in (1,2,6))
        flag=tuple(f for f in [1,2,6] if any(pairs(p,39,f)))
        first=next((q,f,row) for q in range(3,40,4) for f in (1,2,6) for row in pairs(p,q,f))
        print('path',p,'u,v',u,v,'p mod 27',p%27,'39 families',flag,'first',first)
        assert bool(flag)==(p in [3361,49296900241])

def rational_control():
    # Rational function decomposition valid only at primes for a step missing 3.
    def par(p):
        return (p+3)//8,Fraction(p*p+3*p+8,24)
    for p in [5,13,29,37]:
        A,B=par(p)
        assert B.denominator==1 and 8*A*B==p*(A+B)+1
    assert par(21)[1].denominator==3

def refine(extra):
    # The 11-by-27 cover, independent of any restrictions at 5, 7 and 13.
    for x in range(193,8*27*11,264):
        if x%9==4:triple(x,3,(5,1,5))
        elif x%9==7:triple(x,5,(9,1,11))
        elif x%27==10:triple(x,4,(1,11,27))
        elif x%27==19:triple(x,7,(1,11,27))
        else:assert x%27==1
    # Explicit three-branch test with one extra congruence each.
    from sympy.ntheory.modular import crt
    routes={7:(19,4,(11,2,247)),4:(23,6,(598,11,5703)),12:(31,5,(403,2,495))}
    for x in sorted(extra):
        if x%11!=6:continue
        l,f,w=routes[x%13]
        P,N=map(int,crt([L,l],[x,1]))
        assert N==L*l
        for z in (P,P+N):triple(z,f,w)
    # Check all refinements by 19 on the five least-nonsquare-13 classes.
    roots=sorted(x for x in extra if x%11==9)
    S={x+j*L for x in roots for j in range(19) if (x+j*L)%19}
    assert len(S)==90
    for m,r,w in formulas(19*L,19*L):
        if m%19==0 and (r-1)%gcd(m,24)==0:
            for x in tuple(S):
                if x%m==r:
                    triple(x,FAMILY[w[0]],w[1:4])
                    S.remove(x)
    outcome={x:sorted(y%19 for y in S if y%L==x) for x in roots}
    assert outcome=={112561:[1,17],1073521:[1,13,17],2514961:[1,13],2995441:[1,17],3956401:[1,17]}
    print('mod 19 lifts',outcome)
    assert 1766881 in extra and isprime(1766881)
    assert (1,41,14,32321) in pairs(1766881,3,2)
    triple(1766881,2,(1,41,3))

if __name__=='__main__':
    used,extra=menu()
    result=csv_text(used,extra)
    refine(extra)
    for name,data in result.items():
        assert Path(name).read_text()==data,name
    rational_control()
    path_examples()
