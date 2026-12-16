from research_paths import CLAUDE, SNAPSHOT
from recurrence import *
import sys
r=int(sys.argv[1])
K=255
L=lcm(24,*(4*q*modulus(q,K) for q in shifts(K)))
for l in (11,13):
 while L%l==0:L//=l
for i in range(1,13):
 p=1+L*(((r-1)*pow(L,-1,11**4))%11**4)
 p+=11**4*L*(((i-p)*pow(L*11**4,-1,13**4))%13**4)
 print(r,i,[q for q in shifts(K) if test(p,q,K)[1]][:12])
