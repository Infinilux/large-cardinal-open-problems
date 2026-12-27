#!/usr/bin/env python3
"""Exact integer/rational certificate for improved spin-domain prefactor."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import comb

SEED={
    1: 0,
    2: (1,1),
    3: (1,(1,1)),
    4: (1,(0,(0,0))),
    5: (1,((0,0),(0,0))),
    6: (((0,1),(0,1)),(1,1)),
    7: (((0,1),(1,(0,0))),(0,0)),
    8: ((((0,1),(1,(0,0))),1),(1,1)),
}

def head_vector(tree):
    """Independent direct enumeration from definition (1), not merge recurrence."""
    spin=[]
    rules=[]
    def visit(t):
        if isinstance(t,int):
            k=len(spin)
            spin.append(t)
            return [k]
        a,b=map(visit,t)
        for i in range(len(a)):
            for j in range(i+1,len(a)):
                u,v=a[i],a[j]
                for w in b:
                    rules.append((u,v,w,spin[u]==spin[v])) # True = 1N3
        for u in a:
            for j in range(len(b)):
                for k in range(j+1,len(b)):
                    v,w=b[j],b[k]
                    rules.append((u,v,w,spin[v]!=spin[w]))
        return a+b
    L=visit(tree)
    n=len(spin)
    assert L==list(range(n)) and len(rules)==comb(n,3)
    assert len({r[:3] for r in rules})==len(rules)
    chain=[tuple(i for i in L if spin[i]==c) for c in (0,1)]
    v=[0]*(1+max(map(len,chain)))
    for order in permutations(L):
        pos=[0]*n
        for j,i in enumerate(order):
            pos[i]=j
        if not all((pos[a]<max(pos[b],pos[c])) if bottom
                   else (pos[c]>min(pos[a],pos[b]))
                   for a,b,c,bottom in rules):
            continue
        c=spin[order[0]]
        h=0
        while h<len(chain[c]) and order[h]==chain[c][h]:
            h+=1
        for j in range(h+1):
            v[j]+=1
    return v

@lru_cache(None)
def kernel(i,j):
    if i==0 or j==0:
        return int(i==0 and j==0)
    return comb(i+j-2,i-1)

def mm(A,B):
    # Integer matrix product, no float arithmetic.
    BT=list(zip(*B))
    return [[sum(a*b for a,b in zip(row,col))
             for col in BT] for row in A]

def mv(A,x):
    return [sum(a*b for a,b in zip(row,x)) for row in A]

def q_next(q):
    """Recurrence (7)-(9) of arXiv:2612.32241v1."""
    m=len(q)-1
    T=[[kernel(i,j) for j in range(m+1)] for i in range(m+1)]
    body=mm(mm(q,T),q)
    out=[[0]*(2*m+1) for i in range(2*m+1)]
    for i in range(m+1):
        out[i][:m+1]=body[i]
    for p in range(1,m+1):
        for j in range(m+1):
            a=sum(comb(m+t-p-1,m-1)*q[t][j]
                  for t in range(p,m+1))
            out[m+p][j]=out[j][m+p]=a
        for r in range(1,m+1):
            out[m+p][m+r]=2*comb(2*m-p-r,m-p)
    return out

Q={2:[[2,2],[2,2]]}
for n in (2,4,8,16,32,64,128,256):
    Q[2*n]=q_next(Q[n])
known={2:2,4:8,8:168,16:95216,32:35793624160,
       64:5348038114589000108736}
for n,k in known.items():
    assert Q[n][0][0]==k,(n,Q[n][0][0],k)
    print("Q",n,"count",k)

V={}
tested=0
from math import factorial
for n,t in SEED.items():
    v=head_vector(t)
    V[n]=v
    tested+=factorial(n)
    print("Seed",n,"head count",v)
assert tested==46233

# x_s has one terminal block of size ((s-1) mod 8)+1, preceded by
# the descending binary blocks of (s-r) of size at least eight.
X=dict(V)
for s in range(9,513):
    n=1<<((s-1).bit_length()-1)
    x=X[s-n]
    K=[[kernel(i,j) for j in range(len(x))] for i in range(n//2+1)]
    X[s]=mv(Q[n],mv(K,x))

# Rational constants certified in Theorem 4.1 and Section 5.
L=F("2.2348803163620273")
A=F("0.23761446759846")
D=F(1,10**15)
S=F("0.0000000000000080002")
z=F(201,100)
# Improved uniform prefactor; exact rational.
c1=F("0.26835")
c2=F("0.317")
factor=A*(1-16*S)**2*(1-40*D)
d=Q[512][0][0]
m=max(map(len,X.values()))-1
w=[sum(Q[512][i][0]*kernel(i,j) for i in range(257))
   for j in range(m+1)]
zpow=[z**j for j in range(m+1)]
# Two-ended construction: a monochromatic two-leaf left block.
y=[2,1,1]
assert V[2]==y
ynorm=sum(a*b for a,b in zip(zpow,y))
c0=F(sum(a*b for a,b in zip(w,y)),d)-S*ynorm
assert c0>0 and ynorm<=5*c0
assert c2*L<=1 and c2*L**2<=2
print("two-ended initial row and N=1,2 checks passed")
power=L
stand1=attached1=stand2=attached2=0
for s in range(1,513):
    x=X[s]
    # Exact inner product u_512^T T x_s and weighted l1 norm.
    core=F(sum(a*b for a,b in zip(w,x)),d)
    norm=sum(a*b for a,b in zip(zpow,x))
    bracket=core-(S+5*D)*norm
    rhs1=c1*power
    assert F(x[0])>=rhs1,("one-ended standalone",s)
    stand1+=1
    assert factor*bracket>=rhs1,("one-ended attached",s)
    attached1+=1
    rhs2=c2*power*L**2
    yTx=sum(y[i]*kernel(i,j)*xj for i in range(len(y)) for j,xj in enumerate(x))
    assert yTx>=rhs2,("two-ended standalone",s)
    stand2+=1
    assert factor*c0*bracket>=rhs2,("two-ended attached",s)
    attached2+=1
    power*=L
print("permutations tested:",tested)
print("one-ended standalone checks:",stand1,"attached checks:",attached1)
print("verified one-ended uniform prefactor",c1)
print("two-ended standalone checks:",stand2,"attached checks:",attached2)
print("verified two-ended uniform prefactor",c2)

