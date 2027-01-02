"""Independent local consistency controls. No assertion of existence is tested here."""
from pathlib import Path
from subprocess import check_output
import sympy as s
a,b,c,d,p,e,R,t,J=s.symbols('a b c d p e R t J')
A=s.Matrix([[a,b],[c,d]])
K=s.Matrix([[0,-1],[1,0]])
B=A*K*A.inv()
assert s.factor((B[1,0]-B[0,1])*A.det()-sum(x*x for x in A))==0
assert s.expand(sum(x*x for x in A)-2*A.det()-(a-d)**2-(b+c)**2)==0
assert s.factor(B.trace())==0 and s.factor(B.det())==1
assert s.factor((A*K).det()-A.det())==0
# Normalization and centrifugal correction at the center.
x=s.symbols('x')
U=t/(2*e*(1+e*x)**2)
az=s.diff(U,x).subs(x,(R-1)/e)
assert s.simplify(az+t/R**3)==0
lap=2*p/(J*R)+e*az/R+s.diff(U,x,2).subs(x,(R-1)/e)
assert s.simplify(lap-2*p/(J*R)-2*e*t/R**4)==0
assert s.simplify(lap-2*p/(J*R)-3*e*t/R**4)!=0
# For center coefficient alpha=2 the regular second mode has exponent zero.
n=s.symbols('n')
P=s.Matrix([[0,1],[n*n-4,-4]])
assert s.factor(P.charpoly(x).as_expr()-(x+2-n)*(x+2+n))==0
# Normalization of the physical mass and the ADM integral for a radial 1/d term.
xyz=s.symbols('x1 x2 x3',real=True)
radius=s.sqrt(sum(a*a for a in xyz))
def adm(coef):
    H=coef*s.eye(3)/radius
    flux=sum((s.diff(H[i,j],xyz[j])-s.diff(H[j,j],xyz[i]))*xyz[i]/radius
             for i in range(3) for j in range(3))
    return s.simplify(flux*4*s.pi*radius**2/(16*s.pi))
assert adm(2*s.pi)==s.pi and adm(-2*s.pi)==-s.pi
root=Path(__file__).parent
pdf=check_output(['pdftotext','-layout',str(root/'ring.pdf'),'-']).decode()
pages=pdf.strip().split('\f')
assert len(pages)==18 and all(len(page)>1000 for page in pages) and '??' not in pdf
assert 'Overfull' not in (root/'build/ring.log').read_text()
print('Center gradient, area, mode, ADM scaling and 18-page PDF checks passed.')
