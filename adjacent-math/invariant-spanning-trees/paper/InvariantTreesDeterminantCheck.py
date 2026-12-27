"""Check the exact upper/lower comparisons for n=7,8,9,10."""
def det(A):
    # Fraction-free Bareiss, positive definite cofactors require no pivots.
    A=[row.copy() for row in A]
    m=len(A); prev=1
    for k in range(m-1):
        p=A[k][k]
        assert p>0
        for i in range(k+1,m):
            for j in range(k+1,m):
                val=A[i][j]*p-A[i][k]*A[k][j]
                q,r=divmod(val,prev)
                assert r==0
                A[i][j]=q
        for i in range(k+1,m):A[i][k]=0
        prev=p
    return A[-1][-1]

for n in range(7,11):
    m=n-2
    path_n=m-1 if n==7 else m
    L=[[0]*m for _ in range(m)]
    for i in range(m):
        for j in range(i+1,m):
            if j==i+1 and j<path_n:continue
            L[i][i]+=1;L[j][j]+=1
            L[i][j]-=1;L[j][i]-=1
    tau=det([row[:-1] for row in L[:-1]])
    UB=max(f**(f-1)*n**((n-f)//2-1) for f in range(1,n-2))
    if n%2==0: UB=max(UB,n**(n//2-1))
    LB=(m-1)*tau
    print(n,UB,tau,LB)
    assert UB<LB
