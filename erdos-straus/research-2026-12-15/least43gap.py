"""Exact overlap identity and the two initial positions. Local controls only."""
from math import gcd,isqrt
from signed_arc43 import check,cert,info,step,divisors
def analyze(p,f,Q):
 n,M,H,e,_=info(p,f,Q)
 assert e==0
 Hp=M*M//H
 S=gcd(H,Hp)
 A=isqrt(H//S);B=isqrt(Hp//S)
 assert H==S*A*A and Hp==S*B*B and gcd(A,B)==1
 assert M==S*A*B and n%S==0 and (A+B)%Q==0
 C=(A+B)//Q
 assert n==S*A*C
 T=p//(4*S)+1
 d=4*S*T-p
 j=(f-d)//(4*S)
 k=(4*M*n//H-p-d)//(4*S)
 a=(d*Q-1)//(4*S)
 assert 0<a<Q and 4*S*a==d*Q-1
 assert A*A==a+j*Q and B*B==a+k*Q
 assert C*C*(Q+a)+(j-1)*(k-1)==(T+1)**2
 assert (j<=1)==(f<8*S)==(A*A<2*Q)
 assert (A*C==T+j) and B*C==T+k
 assert A*A%Q==B*B%Q==a and (A+B)%Q==0
 return S,T,d,a,j,k,C
if __name__=='__main__':
 p=337
 assert analyze(p,119,23)==(19,5,43,13,1,12,1)
 for p,Q,f,q in [(157321,11,7,5619),(54365809,43,7,71),(2415658249,35,63,48343151078095)]:
    cert(p)
    for r in range(3,Q+1,4):
        m=(p*r+1)//4
        hits=[(4*h+1)//r for h in divisors(m*m) if (4*h+1)%r==0]
        assert bool(hits)==(r==Q)
    assert min(analyze(p,x,Q)[4] for x in hits)>=2
    assert analyze(p,f,q)[4] in (0,1)
    check(p,f,q)
    print(p,'first Q',Q,'least j',min(analyze(p,x,Q)[4] for x in hits),'other',f,q,analyze(p,f,q))
