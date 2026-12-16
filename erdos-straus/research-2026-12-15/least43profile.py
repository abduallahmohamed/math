from signed_arc43 import a,P,divisors
from math import gcd
f=2231; C=767550
v=(a+f)//(4*C)%f
assert (a+f)%(4*C*f)==4*C*v and P%(4*C*f)==0 and v==1305
T={-pow(4*h,-1,f)%f for h in divisors(C*C)}
def add(S,x):
    return S|{j*x%f for j in S}|{j*x*x%f for j in S}
def ok(S,u):
    return not (add(S,u)&T)
def rem(x):
    return v*pow(x,-1,f)%f
X={x for x in range(f) if gcd(f,x)==1 and ok(add({1},x),rem(x))}
J={x for x in X if all(pow(x,k,f) in X for k in range(1,1057))}
E=sorted(X-J)

def longest(j=1):
    # Even the unprocessed product (as a single block) must miss.
    # Splitting any block only adds residues. A rejected pair cannot
    # be contained in a longer missing list. Enumerate multisets once.
    counts=[];best=[]
    def search(xs,S,u,candidates):
        nonlocal best
        if len(xs)==len(counts):
            counts.append(0)
            best=xs
        counts[len(xs)]+=1
        choices=[x for x in candidates if ok(add(S,x),u*pow(x,-1,f)%f)]
        for i,x in enumerate(choices):
            search(xs+[x],add(S,x),u*pow(x,-1,f)%f,choices[i:])
    assert j in J and ok(add({1},j),rem(j))
    search([],add({1},j),rem(j),E)
    return counts,best

def simultaneous():
    # An actual prime in a mod P attaining the limit even with a 215 miss.
    from signed_arc43 import cert
    z=2624652912107876119
    V=16087**8*14717*z
    p=4*C*V-f
    U,r=divmod(p+215,6888)
    assert p%47==27 and r==0 and p%P==a and 18275*V==41*U+12
    for n in [16087,14717,z,p,U]:cert(n)
    assert [n%f for n in (16087,14717,z)]==[470,1331,1]
    assert V%f==v and U%215==178
    assert not any((4*h*pow(U,i,215)+1)%215==0
                   for h in divisors(1722**2) for i in range(3))
    S={1}
    for x in [470]*8+[1331,1]:S=add(S,x)
    assert not S&T
    assert not add(S,1)&T
    print('simultaneous 215 and 2231 misses',p,'U',U,'z',z,'p mod 47',p%47)

if __name__=='__main__':
    assert len(T)==937 and len(X)==210 and J=={1,714,1128,2230}
    assert {pow(714,k,f) for k in range(3)}=={1,714,1128}
    for j in sorted(J):
        counts,best=longest(j)
        print(j,counts,sum(counts),best,flush=True)
        if j==1:
            assert counts==[1,206,2301,2971,1027,164,26,9,4,1]
            assert best==[470]*8+[1331]
        else: assert len(best)==3
    for j in (714,1128):
        assert add(add(add({1},j),2230),rem(j*2230))&T=={1505,1517}
    S={1}
    for i in range(9):S=add(S,470)
    assert not ok(S,rem(470**9))
    simultaneous()
