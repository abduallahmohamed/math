"""Exhaust the J=2 terminal pairs and all signed recurrence indices."""
from math import gcd,isqrt
out=[]
for m in (1,3,5,7):
    for h in range(1,13,2):
        for U in range(1,7):
            for V in range(U,isqrt((U+m)*(U+2*m))+1):
                if (U+V)%m or gcd(U,V,m)>1:continue
                if (U+V+2*m)*(U+V+m)!=h*m*m*U*V:continue
                u,v=U,V
                mod=2*m*416
                eligible=[]
                for i in range(10000):
                    if u%2==v%2==0 and (u+v)%(2*m)==0:
                        Q=(u+v)//(2*m)
                        if Q%52==19 and Q%32==15:eligible.append(i)
                    u,v=v,((h*m*m-2)*v-3*m-u)%mod
                    if (u,v)==(U,V):break
                assert (u,v)==(U,V)
                print('m,h,U,V,period,indices',m,h,U,V,i+1,eligible)
                out.append((m,h,U,V))
                if eligible:
                    assert (m,h,U,V,i+1)==(1,5,6,7,336) and eligible==[161,329]
assert out==[(1,5,6,7),(1,7,2,3),(3,1,4,5),(3,3,1,2),(5,1,2,3),(7,1,1,6)]
u,v=6,7
for i in range(168):
    if i==161:
        assert (u,v)==(16,0) and (u+v)//2%9==8
    u,v=v,(3*v-3-u)%18
assert (u,v)==(6,7) and (1238161*8+1)%9==6
print('last orbit forces Q=8 mod 9, incompatible with 9|M')
