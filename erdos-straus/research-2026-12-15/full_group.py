"""Pointwise sufficient condition via actual bounded products on both shifted integers."""
from math import gcd, prod, log
from sympy import primerange
from unit_pair import trim, factorint, divisors, explicit, triple

def residues(W,q):
    # d ranges over divisors of W^2. Store one representative per residue.
    reps={1:1}
    for r,e in factorint(W).items():
        r=int(r)
        for a,d in list(reps.items()):
            for j in range(1,2*e+1):
                v=d*r**j
                reps.setdefault(v%q,v)
        if len(reps)==q-1:break
    return reps

def translate(A,r,q):
    return A|{a*r%q for a in A}

def control():
    n=0
    for q in primerange(3,45):
        G=set(range(1,q))
        for W in range(1,101):
            if W%q==0: continue
            R=residues(W,q)
            assert R.keys()=={int(d)%q for d in divisors(W*W)}
            A={d*pow(W,-1,q)%q for d in R}
            assert sum(len(G-translate(A,r,q)) for r in G)==len(G-A)**2
            n+=1
    print('direct divisor and translation identity checks',n)
    for p,q in ((10177,7),(337201,11)):
        for f in (2,6):
            W=trim(p,q,f)[0]
            Z=prod(int(r) for r in factorint(W) if r>q)
            R=residues(Z,q)
            assert len(R)==q-1
            verify(p,q,f,Z,R)
            print('large-prime positive control p q f Z',p,q,f,Z)
    for alpha,h,a,steps in [(.63,.574,.369,22),(.584,.5318,.4158,22)]:
        I=h*log(h/a)-h+a
        gain=h*log(3)-alpha
        delta=gain/2
        assert delta*1.5**steps>alpha and gain<h*log(9/5)
        print('alpha, rate, initial gain, amplified exponent',alpha,round(I,9),round(gain,9),round(delta*1.5**steps,6))

def verify(p,q,f,W,reps):
    d=reps[-pow(4,-1,q)%q]
    explicit(p,q,f,d)
    if f==6:
        y=reps[-W%q]
        g=gcd(y,W)
        A,B=y//g,W//g
        assert (A+B)%q==0 and W%(A*B)==0
        triple(p,1,(A,B,q))

def run():
    with open('big.check') as fp:P=[int(l.split()[0]) for l in fp]
    seen={}
    for p in P:
        for q in primerange(3,144):
            if q%4!=3:continue
            results={}
            for f in (2,6):
                W,V=trim(p,q,f)
                large=prod(int(r) for r in factorint(W) if r>q)
                assert V%large==0
                for name,v in [('trim',V),('large',large)]:
                    if prod(2*e+1 for e in factorint(v).values())<q-1:continue
                    reps=residues(v,q)
                    if len(reps)==q-1:
                        results[name,f]=True
                        verify(p,q,f,v,reps)
                assert not results.get(('large',f)) or results.get(('trim',f))
            for name in ('trim','large'):
                a,b=[bool(results.get((name,f))) for f in (2,6)]
                for status,ok in [('M',a),('N',b),('union',a or b),('both',a and b)]:
                    if ok:seen.setdefault((name,status,p),q)
    for name in ('trim','large'):
        for lim in (55,143):
            print('through',lim,name,'M N union both',
                  *[sum(seen.get((name,status,p),999)<=lim for p in P)
                    for status in ('M','N','union','both')])
        print('first simultaneous examples',name,
              [(p,seen[name,'both',p]) for p in P if (name,'both',p) in seen][:3])
    missed=[p for p in P if ('trim','union',p) not in seen]
    assert len(missed)==6
    for p in missed:
        first=None
        best=[]
        for q in primerange(3,144):
            if q%4!=3:continue
            for f in (2,6):
                v=trim(p,q,f)[1]
                R=residues(v,q)
                best.append((len(R)/(q-1),len(R),q-1,q,f))
                if first is None and -pow(4,-1,q)%q in R:
                    first=(q,f)
                    explicit(p,q,f,R[-pow(4,-1,q)%q])
        print('incomplete',p,'first prime shift and family',first,'densest occupied total q family',max(best)[1:])
    assert any(k[1]=='both' for k in seen)
    assert any(('trim','both',p) not in seen for p in P)
if __name__=='__main__':control();run()
