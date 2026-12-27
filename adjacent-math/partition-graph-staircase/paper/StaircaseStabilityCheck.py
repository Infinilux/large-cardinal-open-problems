"""Compare actual partition adjacencies under Lyudogovskiy's labels."""
from collections import Counter
from itertools import combinations,zip_longest
from functools import lru_cache

@lru_cache(None)
def parts(n,cap):
    if n==0:return ((),)
    return tuple((i,)+p for i in range(min(n,cap),0,-1) for p in parts(n-i,i))

@lru_cache(None)
def tupleparts(n,k):
    if k==0:return ((),) if n==0 else ()
    return tuple((p,)+rest for m in range(n+1) for p in parts(m,m) for rest in tupleparts(n-m,k-1))

def staircase(a,P,Q):
    x=Counter(P);y=Counter(Q);out=[]
    assert sum(P)+sum(Q)<=a
    for i in range(1,a+1):
        L=a+1-i+sum(v for j,v in x.items() if j>=i)
        out.extend([L]*(1+y[a+1-i]))
    return tuple(out)

def dist(a,b):
    return sum(abs(i-j) for i,j in zip_longest(a,b,fillvalue=0))

def graph(k,h,prod):
    labs=[];verts=[]
    for j in range(-h-2,h+3):
        a=k+j
        b=k-j if prod else k-1-j
        u=h-j*j if prod else h-j*(j+1)
        if min(a,b,u)<0:continue
        for P,Q,R,S in tupleparts(u,4):
            labs.append((j,P,Q,R,S))
            verts.append((staircase(a,P,Q),staircase(b,R,S)))
    edges=set()
    for i,j in combinations(range(len(verts)),2):
        if sum(dist(x,y) for x,y in zip(verts[i],verts[j]))==2:
            edges.add((labs[i],labs[j]))
    expected={(x,y) for x,y in combinations(labs,2)
              if x[0]==y[0] and sum(dist(p,q) for p,q in zip(x[1:],y[1:]))==2}
    return labs,edges,expected

for prod in (False,True):
    for h in range(0,6):
        k=h+1 if prod else h+2
        l,e,expect=graph(k,h,prod)
        assert e==expect
        l1,e1,ex1=graph(k+1,h,prod)
        assert l==l1 and e==e1 and ex1==expect
        if prod and h==0:continue
        l0,e0,ex0=graph(k-1,h,prod)
        diff=4*h*h-2*h+2 if prod else 2*h*h+h+1
        assert l==l0 and e<=e0 and ex0==expect and len(e0)-len(e)==diff
        print("product" if prod else "square",h,len(l),len(e0),len(e),diff)
