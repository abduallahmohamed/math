"""Check maximal lists under all fifteen early misses and the inverse-label tests."""
from math import gcd, prod
from quotient_fifths import blocks, cert, divs, ff, five, solutions, start, twentyfive
from shared13 import reach
from mutual_inverse import neg, edge, lifted, inverse_data
from dual import pairs

# Each entry contains the last prime y, p and first successful odd quotient.
data = [
 [(277151400943891,120383140672263329453985841,7),
  (347556088059491,12228086732117412856860432721,3),
  (56341786125491,160564392210059206068599852401,3)],
 [(497621324586497,238682753804254322661290641,17),
  (94208498261651,256604100334925829358321,5),
  (132646975742051,29265495560815646780600401,3)]
]

def factor(i,third):
    return 3**(3+4*i)*13*((233*67**3 if i==0 else 17**3) if third else 211*67**3)

def direct(p,T):
    S=[d for d in divs(T) if 1<d<p and neg(p,d)]
    for d in S:
        a,b,c,K,_=inverse_data(p,d)
        if d>25:
            s=(-2*pow(d,-1,25))%25
            f=T//d
            assert a==(d+25)//2 and 25*b==s*d+2 and K==(f+1)//2
            assert 50*c==s*(d+25)+2 and c>1
            assert (K%c==0)==(25*(f+1)%(s*(d+25)+2)==0)
            assert ((K+1)%a==0)==((f+3)%(d+25)==0)
            if K%c==0:assert d*(d+2)<=25*T
            if (K+1)%a==0:assert d*(d+22)<=T
        assert not edge(p,d) and not lifted(p,d)
    return len(S)

def transfer(p,J,a):
    # All candidate odd quotients L in [3,p) with F1 B=a or F2 d=J.
    # Check the full divisor criteria even where sizes already rule them out.
    F1=[L for L in divs(2*p+a) if 3<=L<p and (L-25)%a==0
        and (2*p+a)//L%8==7]
    assert (p+J)%8==0
    F2=[L for L in divs((p+J)//8) if 3<=L<p and L%2 and (L-25)%J==0]
    if F1:assert J>=16*a+197
    if F2:assert a>=14*J+171
    return F1,F2

def verify(i,third):
    y,p,k=data[third][i]
    cert(y)
    T=2*p+25
    R=T//39
    assert p%82162080==5397841 and T==39*factor(i,third)*y
    assert R%200==13+40*i
    five(p)
    assert any(d%416==175 for d in divs(p+104))==(i==1)
    assert not twentyfive(p)
    assert sum(pow(x,4,25)!=1 for x in ff(R))==([9,11,15] if third else [9,13,17])[i]
    if not third:assert len(blocks(ff(R)))==5+2*i
    assert next(K for K in range(3,k+1,2) if next(solutions(p,K),None))==k
    print('early misses 15, first odd quotient row',next(solutions(p,k))[0])
    Js=[J for J in divs(T) if J%200==23]
    if third:
        assert not Js and T%23
        print('no third target')
        return
    assert len(Js)==[1,5,8][i] and 3**4*13*y in Js
    count=direct(p,T)
    assert count==[80,144,208][i]
    print('negative divisors checked',count,'J count',len(Js))
    for J in Js:
        a=T//J
        assert J>23 and 25<a<p and J<p and neg(p,J) and neg(p,a)
        u=start(p,25,J)
        assert transfer(p,J,a)==([],[])
        if i<2:
            for t,W in enumerate(((p+J)//4,(p*J+1)//4)):
                F=ff(W)
                targets={J-1} if t else {J-1,-p%J}
                assert not targets & reach(J,F)
                print('ordinary shift',J,'N' if t==0 else 'M',sorted(F))
        print('J,alpha,U',J,a,u)

def saturated():
    U={x for x in range(200) if gcd(x,200)==1}
    sets=[]
    for i in range(3):
        R=13+40*i
        avoid={x for x in U if any(a*y%200 in (173,199) for a in (1,3,13,39)
                                for y in (x,R*pow(x,-1,200)))}
        e=3+4*i
        assert next(j for j in range(13) if 3**j%200 in avoid)==e+1
        assert R*pow(3,-e,200)%200==119
        sets.append({x for x in U if all(x*3**j%200 not in avoid for j in range(e+1))})
    B=sets[0]
    assert sets[1]==sets[2]==B and len(B)==48 and {x for x in B if x%40==1}=={1}
    active=sorted(x for x in B if x**4%25!=1)
    def lists(A,S):
        if len(S)==6:
            assert prod(S)%200==119 and 13 in S and 67 in S
            assert [x for x in B if x**4%25==1 and {x*y%200 for y in A}<=B]==[1]
            yield S
        for x in active:
            if S and x<S[-1]:continue
            C={x*y%200 for y in A}
            if C<=B:
                assert len(S)<6
                yield from lists(A|C,S+(x,))
    patterns=list(lists({1},()))
    assert len(patterns)==20
    print('saturated allowed residues',sorted(B))
    print('length six',patterns)

if __name__=='__main__':
    cert(1609)
    assert (2*1609+25)%23==0 and next(pairs(1609,23,6))[0]==1
    assert edge(97,5) and {name for name,_ in lifted(97,5)}=={'lift','swap'}
    for p,J,a,L,f in [(7192321,496023,29,721,1),(26071921,223,233829,917,2)]:
        cert(p)
        assert a*J==2*p+25 and start(p,25,J)
        assert L in transfer(p,J,a)[f-1]
        d=(2*p+L)//a if f==1 else J
        row=next(row for row,_ in solutions(p,L) if row[0]==f and row[2]==(2*p+L)//d)
        print('transfer positive',p,J,a,L,row)
    saturated()
    for third in [False,True]:
        for i in range(3):verify(i,third)
