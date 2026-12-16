"""Initial residue constraints at the first two 71-linked Q with shared factor 2."""
from math import gcd
from sympy import divisors,n_order
from shared13 import ff

def allowed(q,m):
    G={x for x in range(q) if gcd(q,x)==1}
    u=pow(4*m,-1,q)
    T={-pow(4*h,-1,q)%q for h in divisors(m*m)}
    S={x for x in G if not {pow(x,i,q)*pow(u*pow(x,-1,q),j,q)%q
         for i in range(3) for j in range(3)}&T}
    J={x for x in S if {pow(x,i,q) for i in range(n_order(x,q))}<=S}
    print(q,'total',u,'forbidden',len(T),'allowed',len(S),'all powers',len(J),'max order',max(n_order(x,q) for x in J))
    return S,J
if __name__=='__main__':
    for q,m in [(791,1704),(223,142)]:
        S,J=allowed(q,m)
        for p in [20680340677133881,17495197890075668281,1038048773646616213561]:
            U=(p+135)//4544
            B,C=(1582*U-47)//3,1784*U-53
            assert 791*C-2676*B==1 and 1704*B==(791*p+1)//4 and 142*C==(223*p+1)//4
            A={1:1}
            for x in ff((q*p+1)//4):
                A={a*pow(x,i,q)%q:h*x**i for a,h in A.items() for i in range(3)}
            print(p,len(A),A.get(-pow(4,-1,q)%q))
            M=(q*p+1)//4
            assert M%71==0 and M%5041!=0
            H=A[-pow(4,-1,q)%q]
            assert M*M%H==0
            from least43gap import check
            check(p,(4*H+1)//q,q)
            B0={1:1}
            for x in ff(M//71):
                B0={a*pow(x,i,q)%q:h*x**i for a,h in B0.items() for i in range(3)}
            h=B0.get(-pow(284,-1,q)%q)
            assert bool(h)==((q==223)==(p==17495197890075668281))
            if h:check(p,(284*h+1)//q,q)
            print('  stripped support',len(B0),'h',h)
