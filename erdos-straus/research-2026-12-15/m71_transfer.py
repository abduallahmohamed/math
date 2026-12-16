"""Finite congruence checks and strict legal moves from the f=71 double miss."""
from math import gcd
from sympy import divisors
from sympy.ntheory.modular import crt
from least43gap import step,info,check
from shared13 import cert,ff
from m71_shape import extend,seed,forbidden
from m71_lift import frontier
q=71
E={i%35 for i in range(-17,18) if 3<=abs(i)<=13}
assert all({i%d for i in set(range(35))-E}==set(range(d)) for d in [5,7])
I=[len(E&{(x+i)%35 for x in E}) for i in range(1,18)]
print('overlap',I)
assert max(I)==20
allowed=[]
for u in range(3,14):
    J={i for i in range(35) if (u+i)%35 in E and (u-i)%35 in E}
    for h in range(1,18):
        T={j*h%35 for j in range(-9,10)}
        if len(T)==19 and T<=J:allowed.append((u,h))
assert allowed==[(9,17)]
print('reserved log, increment',allowed)
assert pow(2,35,71)==1 and pow(2,16,71)==3
for branch,x in [(7,59),(61,7)]:
    p=int(crt([71,256],[branch,57])[0])
    assert (384*x-71-p)%71==0
    Wset={1,3,x,3*x%q}
    assert [a for a in range(1,71) if {a*b%q for b in Wset}==Wset]==[1]
    assert all((f+p)%71 for f in Wset)
    assert all((f+p)%284 for f in divisors(285))
    for counts in frontier():
        R=seed;D={1,3}
        for r,m in counts.items():
            for _ in range(m):
                R=extend(R,r)
                D|={r*y%71 for y in D}
        assert R==set(range(1,70)) and (-p)%71 not in D
print('all 24 weighted profiles miss only -1, no first three endpoint transfers')
cert(228359)
for w,k,j in [(13,2,0),(16,6,0),(22,2,2),(25,6,2),(4,0,0),(7,0,0)]:
    p,L=map(int,crt([71,256,27,5],[7,57,w,1]))
    U=(p+135)//4544
    assert 4544*U==p+135 and L%(4544*135)==0
    c=(2**k)*(71**j)
    if k==0:
        assert not any((4*h*U**i+1)%135==0 for h in divisors(1136**2) for i in range(3))
        print('no automatic transfer',w,U%135)
        continue
    assert (4*c*U+1)%135==0 and (1136**2)%c==0
    C=2272*(1+135*143)-286*c
    if k==6:
        assert ff(abs(C))==[2]*6+([3,228359] if j==0 else [3,53,67,71])
        assert not any((16*d+1)%143==0 for d in divisors((C//64)**2))
    for a in [p,p+L]:
        H=c*((a+135)//4544)
        Q=(4*H+1)//135
        n,_,h,e,g=info(a,143,Q+8)
        assert g%2==0 and e and 1136*135*h-143*c*n==C
        assert Q%32==(7 if k==2 else 23)
        assert h%8==(0 if k==2 else 4)
        assert step(a,(143,Q+8),2,1)==(135,Q)
        check(a,135,Q)
    print('strict',w,U%135,c)
