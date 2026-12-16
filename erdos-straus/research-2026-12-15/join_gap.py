from lift_gap import S,base,test
from refine_gap import rules
from sympy.ntheory.modular import crt
from collections import Counter
from math import gcd
from prefix_exit import ff
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    T=19*37*S
    A=test(base,S,19)
    B=test(base,S,37)
    for p in base:
        out=[]
        tried=0
        for a in A:
            if a%S!=p:continue
            for b in B:
                if b%S!=p:continue
                P,m=map(int,crt([19*S,37*S],[a,b]))
                assert m==T
                tried+=1
                if rules(P,T):continue
                bad=[]
                for q,x in [(11,2),(23,14)]:
                    U=(P+q)//(q+1)
                    vals=[i%q for i in ff(gcd(U,T//(q+1))) if i%q!=1]
                    if vals and vals!=[x]:bad.append(q)
                out.append((P,bad))
        print('parent',p,'step',T,'tested',tried,'no rule',len(out),'profile survives',sum(not b for _,b in out),out,flush=True)
    from prefix_exit import cert,check
    p=83838322801+204*T
    A,B=(p+11)//12,(p+23)//24
    for x in (p,A,B):cert(x)
    assert A==2*B-1 and A%11==2 and B%23==14
    assert (p+3)%284==0
    print('prime control',p,A,B,'d=3',check(p,3,95))
