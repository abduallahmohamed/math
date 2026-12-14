from research_paths import CLAUDE, SNAPSHOT
from recurrence import *
import sys
r=int(sys.argv[1])
K=511
L=lcm(24,*(4*q*modulus(q,K) for q in shifts(K)))
while L%11==0:L//=11
for i in range(11):
 p=1+L*(((r+11*i-1)*pow(L,-1,121))%121)
 print(r+11*i,[(q,[(shared(W,q,K),W%q) for W in values(p,q)]) for q in shifts(K) if test(p,q,K)[1]][:8])
