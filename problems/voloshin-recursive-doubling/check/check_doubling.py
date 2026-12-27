#!/usr/bin/env python3
"""Exact integer verification for the STS(2047) bicoloring construction.

The main counterexample needs only verify_witness().
The optional finite enumeration proves the least-order assertion using the
necessary conditions and the even-increment transportation criterion in
the paper.  No external solvers, random choices or real arithmetic.
"""
from collections import deque
from itertools import combinations
from math import isqrt

N = (16,32,64,128,256,512)
C = (18,36,74,130,256,510)
D = (
    (0,72,180,36,0,0),
    (576,0,504,72,0,0),
    (1152,2160,0,1424,0,0),
    (2304,4608,8196,0,1532,0),
    (4608,9216,18944,31748,0,1020),
    (9180,18360,37740,66300,129540,0),
)

def verify_witness():
    assert sum(N)+15 == 1023
    assert sum(C) == 1024
    m = len(N)
    assert all(c>0 and c%2==0 for c in C)
    for i in range(m):
        assert D[i][i] == 0
        assert sum(D[i]) == N[i]*C[i]
        for j in range(m):
            assert D[i][j]%2 == 0
            assert 0 <= D[i][j] <= N[i]*C[j]
            if i!=j:
                assert D[i][j]+D[j][i] == C[i]*C[j]
    # Construct the integer per-factor cross-edge counts by cyclic
    # distribution of half-units, and verify every label's total degree.
    loops=[15*c//2 for c in C]
    labels=15
    for i in range(m):
        rows=[[0]*m for _ in range(N[i])]
        k=0
        for j in range(m):
            for _ in range(D[i][j]//2):
                rows[k%N[i]][j] += 2
                k += 1
        assert k == N[i]*C[i]//2
        assert [sum(r[j] for r in rows) for j in range(m)] == list(D[i])
        for r in rows:
            assert r[i] == 0 and sum(r) == C[i]
            labels += 1
            for j,x in enumerate(r):
                assert x%2 == 0 and 0<=x<=C[j]
                if j!=i:
                    loops[j] += (C[j]-x)//2
                    assert x+2*((C[j]-x)//2) == C[j]
    assert labels == 1023
    assert loops == [c*(c-1)//2 for c in C]
    total=sum(loops)+sum(C[i]*C[j] for i,j in combinations(range(m),2))
    assert total == 1024*1023//2 == labels*512
    print("Witness: 1023 labels; aggregate loop counts:",loops,
          "; edges:",total,"; all checks passed.")

def feasible(n,c):
    m=len(n)
    pairs=list(combinations(range(m),2))
    size=m+len(pairs)+2
    s,t=size-2,size-1
    cap=[[0]*size for _ in range(size)]
    for i in range(m):
        cap[i][t]=n[i]*c[i]//2
    for p,(i,j) in enumerate(pairs,m):
        supply=c[i]*c[j]//2
        cap[s][p]=supply
        cap[p][i]=min(supply,n[i]*c[j]//2)
        cap[p][j]=min(supply,n[j]*c[i]//2)
    demand=sum(cap[i][t] for i in range(m))
    if sum(cap[s]) != demand:
        return False
    value=0
    while value<demand:
        prev=[-1]*size
        prev[s]=s
        q=deque([s])
        while q and prev[t]<0:
            v=q.popleft()
            for u,w in enumerate(cap[v]):
                if w>0 and prev[u]<0:
                    prev[u]=v
                    q.append(u)
        if prev[t]<0:
            return False
        v=t
        add=demand-value
        while v!=s:
            add=min(add,cap[prev[v]][v])
            v=prev[v]
        v=t
        while v!=s:
            p=prev[v]
            cap[p][v]-=add
            cap[v][p]+=add
            v=p
        value+=add
    return True

def enumerate_increments(h):
    """All nonempty proper supports, even positive increments.

    Necessary:
      c_i >= 1+sum of missed old class sizes,
      c_i <= min(N/2, n_i+n_j over other active j),
      sum c_i=N and sum(c_i^2+2*n_i*c_i)=N^2.
    Tightening bounds via their sum preserves every solution.
    """
    total=1<<h
    old=[1<<i for i in range(h)]
    scanned=arithmetic=flows=0
    for mask in range(1,total-1):
        ns=[x for x in old if x&mask]
        k=len(ns)
        if k<2:
            continue
        missing=total-1-sum(ns)
        lo=[2*((missing+2)//2)]*k
        hi=[2*(min(total//2,ns[i]+min(ns[j] for j in range(k) if j!=i))//2)
            for i in range(k)]
        for i in range(k):
            lo[i]=max(lo[i],total-sum(hi[j] for j in range(k) if j!=i))
            hi[i]=min(hi[i],total-sum(lo[j] for j in range(k) if j!=i))
        if any(x>y for x,y in zip(lo,hi)) or sum(lo)>total or sum(hi)<total:
            continue
        lower=[sum(lo[i:]) for i in range(k+1)]
        upper=[sum(hi[i:]) for i in range(k+1)]
        def search(i,S,E,pre):
            nonlocal scanned,arithmetic,flows
            scanned+=1
            if S+lower[i]>total or S+upper[i]<total or E>total*total:
                return
            if i==k-2:
                L=total-S
                A,B=ns[i:i+2]
                # Let x,y=L-x be the final two positive increments.
                # Then 2*x*x+2*(A-B-L)*x+
                # (E+L*L+2*B*L-total*total)=0.
                b=A-B-L
                constant=E+L*L+2*B*L-total*total
                disc=b*b-2*constant
                if disc<0:
                    return
                r=isqrt(disc)
                if r*r!=disc:
                    return
                for num in set((-b-r,-b+r)):
                    if num%2:
                        continue
                    x=num//2
                    y=L-x
                    if x%2 or y%2 or not (lo[i]<=x<=hi[i] and lo[i+1]<=y<=hi[i+1]):
                        continue
                    cs=pre+[x,y]
                    assert sum(cs)==total
                    assert sum(z*z+2*u*z for u,z in zip(ns,cs))==total*total
                    arithmetic+=1
                    flows+=int(feasible(ns,cs))
                return
            for c in range(lo[i],hi[i]+1,2):
                search(i+1,S+c,E+c*c+2*ns[i]*c,pre+[c])
        search(0,0,0,[])
    return scanned,arithmetic,flows

if __name__=='__main__':
    import sys
    verify_witness()
    if '--least-order' in sys.argv:
        expected=[
            (0,0,0),(2,0,0),(9,0,0),(32,0,0),(136,0,0),
            (775,0,0),(6040,7,0),(64208,49,0),(958758,324,6)
        ]
        for h in range(2,11):
            counts=enumerate_increments(h)
            print("old h =",h,"; recursive calls, arithmetic vectors, feasible flows =",counts)
            assert counts==expected[h-2]
        print("All finite least-order checks passed.")
