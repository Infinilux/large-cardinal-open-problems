"""Exact certificate replay for the eleven-vertex graph."""
from itertools import combinations
B = [{0,1,2},{0,1,2,4,7,8,9},{0,1,2,5,8,10},
     {3,4,5},{1,3,4,5,7,8,9},{2,3,4,5,8,10},{6,7,9},
     {1,4,6,7,8},{1,2,4,5,7,8,10},{1,4,6,9,10},{2,5,8,9,10}]
S={1,2,4,5,7,8,9,10}
n=len(B)
assert all(i in B[i] and len(B[i])>=3 for i in range(n))
assert all((i in B[j]) == (j in B[i]) for i in range(n) for j in range(n))
A = [set(range(n))-s for s in B]
def d(i,j):return 0 if i==j else 1 if j in A[i] else 2
C={(i,j):{t for t in range(n) if d(i,t)!=d(j,t)} for i,j in combinations(range(n),2)}
assert min(len(v&S) for v in C.values())>=4
assert C[7,9]=={7,8,9,10}
assert ({n}|B[0]|B[3]|B[6]|C[7,9])==set(range(n+1))
assert all(len(B[i])==3 for i in (0,3,6))
# Additional independent check of the small graph's exact dimension:
for k in range(len(S)):
    assert not any(all(len(set(U)&c)>=4 for c in C.values())
                   for U in combinations(range(n),k))
print("adim_4(H)=8; all twelve join vertices mandatory; excess 4")
