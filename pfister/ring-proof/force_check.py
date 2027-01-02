"""Cross-check of section 5 via two independent linearizations of the same source.

Quadrature compares literal Lagrangian differences of the acceleration kernel
with Eulerian Poisson harmonics. The flat-core profile is the paper's example.
These are floating point diagnostic samples, not a uniform inverse bound.
"""
import numpy as np
from scipy.special import expit, roots_legendre
from scipy.integrate import quad

def profile(r, derivative=False):
    t=np.clip((np.asarray(r)-1/3)*1.5,1.e-9,1-1.e-9)
    arg=1/t-1/(1-t)
    if derivative:
        return -1.5*expit(arg)*expit(-arg)*(1/t**2+1/(1-t)**2)
    return expit(arg)

def integrate(fun,a,b):
    return quad(fun,a,b,points=[1/3] if a<1/3<b else None,
                epsabs=1.e-13,epsrel=1.e-13)[0]

norm=2*np.pi*integrate(lambda r: r*profile(r),0,1)
def p(r):
    return 2*np.pi*integrate(lambda x:x*profile(x),0,min(r,1))/(norm*r*r)

def polar(r,n):
    return np.array([r**(n-1)*(1+.2*r*r), -r**(n-1)*(1-.3*r*r)])

def cartesian(r,theta,n):
    f,d=polar(r,n)
    return np.exp(1j*theta)*(f*np.cos(n*theta)+1j*d*np.sin(n*theta))

def kernel(r,theta,n,N):
    # Center rays at the target. The compact integration disk has radius 1.
    a=r*np.exp(1j*theta)
    unit=np.exp(2j*np.pi*np.arange(N*4)/(N*4))
    v=(unit*a.conjugate()).real
    end=np.sqrt(1-r*r+v*v)-v
    nodes,wt=roots_legendre(N)
    t=(1+nodes[:,None])*end/2
    b=a+t*unit
    dz=cartesian(r,theta,n)-cartesian(abs(b),np.angle(b),n)
    # Gradient of log distance is 1/conjugate(a-b).
    deriv=-dz.conj()/(t*unit.conj())**2
    weight=profile(abs(b))*t*end/2*wt[:,None]*2*np.pi/(4*N*norm)
    return np.sum(weight*deriv)

def harmonic(r,theta,n):
    def source(x):
        f,d=polar(x,n)
        fp=(n-1)*f/x+.4*x**n
        return -(profile(x,True)*f+profile(x)*(fp+(f+n*d)/x))/norm
    inner=integrate(lambda s:s*(s/r)**n*source(s),0,r)
    outer=integrate(lambda s:s*(r/s)**n*source(s),r,1)
    radial=np.pi*(inner-outer)/r
    tang=np.pi*(inner+outer)/r
    f,d=polar(r,n)
    frozen=np.exp(1j*theta)*((2*np.pi*profile(r)/norm-p(r))*f*np.cos(n*theta)
                            +1j*p(r)*d*np.sin(n*theta))
    moving=np.exp(1j*theta)*(radial*np.cos(n*theta)+1j*tang*np.sin(n*theta))
    return frozen+moving, frozen

def compare(N):
    errors=[]
    controls=[]
    for r,theta in [(.17,.21),(1/3,.49),(.58,.84),(.91,1.15)]:
        for n in [1,2,3,7,13]:
            calc=kernel(r,theta,n,N)
            target,wrong=harmonic(r,theta,n)
            errors.append(abs(calc-target))
            controls.append(abs(calc-wrong))
    return max(errors),max(controls)
if __name__=='__main__':
    low,bad1=compare(112)
    high,bad2=compare(224)
    print(f'20 samples, max absolute error 112 rays x 4 {low:.5g}, 224 x 4 {high:.5g}')
    print(f'Negative control omitting source variation, max error {bad2:.5g}')
    assert high<1.e-7 and high<max(low*.25,1.e-12) and min(bad1,bad2)>1
