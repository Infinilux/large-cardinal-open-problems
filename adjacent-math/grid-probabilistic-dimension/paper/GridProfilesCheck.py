"""Independent exhaustive check of the grid-profile formula on small boards."""
from math import comb
from functools import lru_cache
from itertools import combinations
from fractions import Fraction

def C(n,k): return comb(n,k) if 0 <= k <= n else 0
def add(dst,src,v=1):
    for i,a in enumerate(src):dst[i]+=a*v
def mul(x,y):
    out=[0]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):out[i+j]+=a*b
    return out

@lru_cache(None)
def E(r,s):
    out=[0]*(r*s+1)
    for i in range(r+1):
        for j in range(s+1):
            add(out,[C(i*j,k) for k in range(i*j+1)],(-1)**(r+s-i-j)*C(r,i)*C(s,j))
    return out

@lru_cache(None)
def I(r,s):
    out=E(r,s).copy()
    for i in range(1,r):
        for j in range(1,s):add(out,mul(I(i,j),E(r-i,s-j)),-1)
    return out

def formula(a,b):
    n=a*b
    R=[0]*(n+1);M=R.copy()
    for r in range(1,a+1):
        for s in range(1,b+1):
            H=[2*i-e for i,e in zip(I(r,s),E(r,s))]
            x=C(a-2,r-2);y=C(b-2,s-2)
            add(R,H,x*C(b,s)+y*C(a,r)-x*y)
            add(M,H,x*y)
    for s in range(2,b+1):R[s]-=(a-2)*C(b-2,s-2)
    for r in range(2,a+1):R[r]-=(b-2)*C(a-2,r-2)
    return R,R.copy(),M

def actual(a,b):
    v=[(x,y) for x in range(a) for y in range(b)]
    d=lambda p,q:abs(p[0]-q[0])+abs(p[1]-q[1])
    e=[(u,w) for u,w in combinations(v,2) if d(u,w)==1]
    dv=[[d(s,u) for s in v] for u in v]
    de=[[min(d(s,u),d(s,w)) for s in v] for u,w in e]
    n=len(v)
    outs=[]
    for ds in (dv,de,dv+de):
        masks=set()
        for x,y in combinations(ds,2):masks.add(sum((1<<i) for i,(p,q) in enumerate(zip(x,y)) if p==q))
        maxm=[m for m in masks if not any(m!=mm and m&mm==m for mm in masks)]
        R=[0]*(n+1)
        for s in range(1<<n):
            if not any(s&m==s for m in maxm):R[s.bit_count()]+=1
        outs.append(R)
    return tuple(outs)

if __name__=='__main__':
    for a,b in [(2,2),(2,3),(2,4),(2,5),(3,3),(3,4),(3,5),(4,4)]:
        r=formula(a,b); q=actual(a,b)
        assert r==q,(a,b,r,q)
        n=a*b
        expect=[sum((Fraction(n*(C(n,k)-R[k]),(n-k)*C(n,k)) for k in range(n)),Fraction()) for R in r]
        print(a,b,expect)
