"""Maximum total prime multiplicity V=(p+167)/7752 for a two-position miss at 167."""
from sympy import divisors
from math import gcd
n=1938
goal=[0]*167
for h in divisors(n*n):
    x=-pow(4*h,-1,167)%167
    goal[x]=max(goal[x],gcd(h,n*n//h))
def advance(s,r):
    t=s.copy()
    w=r if r in (2,3,5,7,11,13,17,19) else 21
    for a,b in s.items():
        x=a*r%167
        y=x*r%167
        c=min(21,w*b)
        if goal[x]*c>=21 or goal[y]*b>=21:return
        t[x]=max(t.get(x,0),c)
        t[y]=max(t.get(y,0),b)
    return t
def tree(s,lo,word):
    cnt[len(word)]=cnt.get(len(word),0)+1
    if len(word)>=len(best):
        if len(word)>len(best): witnesses.clear()
        best[:]=word
        witnesses.append(word)
    for r in range(lo,167):
        t=advance(s,r)
        if t:tree(t,r,word+[r])
if __name__=='__main__':
    cnt={};best=[];witnesses=[]
    tree({1:1},1,[])
    print(cnt,len(witnesses),witnesses[:10])
    assert cnt=={0:1,1:70,2:264,3:85,4:11,5:1} and witnesses==[[2]*5]
    assert [h for h in divisors(n*n) if any((4*h*2**i+1)%167==0 for i in range(11))]==[6137]
    assert all(not goal[pow(2,i,167)] for i in range(1,11))
    from shared13 import cert
    from least43gap import analyze
    for t,a in [(100243589,2317681),(6922319,15341041)]:
        V=503**4*t
        p=7752*V-167
        for q in [503,t,p]:cert(q)
        assert t%167==503%167==2 and p%17907120==a
        N=n*V
        hits=[(h,gcd(h,N*N//h)) for h in divisors(N*N) if (4*h+1)%167==0]
        assert hits==[(6137,17)] and analyze(p,167,147)[4]==2
        print('sharp',p,V,hits)
    # Six copies of the extremal residue permit a singleton, even if the primes coincide.
    assert (4*17*3*2**13+1)%167==0
    assert not advance(advance(advance(advance(advance(advance({1:1},2),2),2),2),2),2)
