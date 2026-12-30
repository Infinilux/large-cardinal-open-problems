# Spectrum-dependent Nyström bounds and exact equality families

Source: Amsel et al., *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*, arXiv:2602.05394v3, Problem 4.7, PDF p. 36, https://arxiv.org/pdf/2602.05394v3#page=36.

**Status:** rigorous partial answers, independently mathematically checked. General optimal tightness factor remains undetermined. No Lean formalization is claimed.

Let λ_1≥...≥λ_n>0 be the eigenvalues of K, 1≤k≤n−1, and m=n−k. The quantities in Problem 4.7 are x_k, the maximum over real symmetric positive definite K of this spectrum of its best k-column Nyström trace error, and y_k=(k+1)e_{k+1}(λ)/e_k(λ), the spectrum-only volume-sampling average. Let L=K^{-1}. For any selected set I with complement J, the Nyström residual is zero off J×J and equals L_J^{-1} on that block by the Schur complement formula. Write E(J)=Tr L_J^{-1}. Positive volume-sampling weights imply min E≤y_k for every K, so x_k≤y_k.

## 1. Universal improvement and a spectrum-dependent lower bound

For each r=1,...,m put j=k+r, D_j=(Σ_{i=1}^j λ_i^{-1})/j and H_j=1/D_j. Then

x_k≥max_{1≤r≤m} (r H_{k+r}+Σ_{i>k+r}λ_i).

Proof: rotate the first j reciprocal eigenvalues to a symmetric j×j block with constant diagonal D_j (Schur–Horn), leaving the other diagonal entries λ_i^{-1} unchanged. For any selected I with t elements outside this block, the unselected block has r+t elements. The trace of its inverse is at least (r+t)/D_j by scalar convexity of inversion applied to its eigenvalues (its diagonal is constant). The remaining tail diagonal contributes Σ_{i>j}λ_i minus at most t λ_{j+1}, when j<n. Since H_j≥λ_j≥λ_{j+1}, the combined error is at least rH_j+Σ_{i>j}λ_i. For j=n there is no tail and t=0. The construction is isospectral, proving the bound.

Set H=H_{k+1}. The elementary symmetric polynomial identity

m e_k(λ)=Σ_{|T|=k+1}(∏_{i∈T}λ_i)·Σ_{i∈T}1/λ_i

follows by counting how many times each k-subset product occurs. As each inner reciprocal sum is at least Σ_{i≤k+1}1/λ_i, we obtain y_k≤mH. Taking r=1 in the lower bound gives

y_k/x_k≤mH/(H+Σ_{i>k+1}λ_i)≤m.

The usual other bound y_k/x_k≤k+1 follows from e_{k+1}≤e_k Σ_{i>k}λ_i and x_k≥Σ_{i>k}λ_i (rank-k approximation lower bound for trace error). Consequently

1≤ y_k/x_k ≤ min(k+1,n−k),

an improvement especially for near-full selection. We do not assert that this factor is optimal.

## 2. Exact equality cases

For k=1, let α=Tr K²/Tr K, constant over the isospectral orbit. The symmetric matrix K²−αK has trace zero. By Schur–Horn there is an orthogonal conjugation making its whole diagonal zero, and the corresponding K has (K²)_{ii}=α K_{ii} for all i. Selecting coordinate i yields trace error Tr K−(K²)_{ii}/K_{ii}=Tr K−α=2e_2/e_1=y_1, independently of i. Thus x_1=y_1. The source already shows x_{n−1}=y_{n−1}.

For every k there is also equality whenever all but one of the eigenvalues of L are equal: write L=aI+b uu^T with u=(1,...,1)/sqrt(n), a>0, a+b>0. For all J of size m the block has eigenvalues a with multiplicity m−1 and a+bm/n once. Its inverse trace is (m−1)/a+1/(a+bm/n), constant over J. Its minimum equals its volume-sampling average, proving x_k=y_k for that spectrum.

## 3. A precise equality criterion for m=2 and two-level spectra

Suppose n≥3, k=n−2, and L has two distinct positive eigenvalues a,b with positive multiplicities n−r,r. Let S=Tr L and c=1/y_k. Equality x_k=y_k means some isospectral K has every pair error equal to y_k: the maximum is attained on the compact orthogonal orbit, and the sampling weights are all positive. Write d_i=L_{ii}. For i≠j,

L_{ij}²=d_i d_j−c(d_i+d_j)

by the formula for a 2×2 inverse trace. Summing squares in row i gives (L²)_{ii}=d_i(S−c(n−2))−cS. But the two-eigenvalue identity is L²=(a+b)L−ab I. Hence

[S−c(n−2)−a−b] d_i=cS−ab.

In reciprocal eigenvalues μ_i=1/λ_i, the elementary symmetric polynomial formula is y_k=(n−1)e_1(μ)/e_2(μ), so cS=e_2(μ)/(n−1). The cross terms in e_2(μ) contribute r(n−r)ab≥(n−1)ab and there is at least one positive same-eigenvalue term because n≥3. Thus cS−ab>0, and the coefficient on the left cannot vanish. All d_i are equal, so all off-diagonal absolute values are equal as well.

Conversely, these equalities make every two-by-two inverse trace equal. Writing L=aI+(b−a)P for an orthogonal rank-r projection, the condition is precisely that P have constant diagonal and constant off-diagonal absolute value. Equivalently the rows of an orthonormal-column matrix representing P are a scaled real equiangular tight frame. Thus equality in this problem for such spectra is equivalent to existence of that frame.

## 4. Quantitative strict gap in dimension four

Let n=4, k=2, and let L have eigenvalues a,a,b,b with 0<a<b. Set Δ=b−a and C=a+b. We prove the explicit bound

x_2/y_2 ≤ 1−(1−a/b)²/144 <1.

Write L=aI+ΔP, where P=UU^T for a 4×2 matrix U with orthonormal columns. For a pair J write p_J=det P_J=w_J², where w_J is the corresponding signed 2×2 minor of U. Cauchy–Binet gives Σ_J p_J=1. If J^c is its complementary pair, then U_J^T U_J+U_{J^c}^T U_{J^c}=I_2, so the determinant identity gives Tr P_J=1+p_J−p_{J^c}. Put t=p_J−p_{J^c}, q=(p_J+p_{J^c})/2. Then

D_J=det L_J=ab+Δ²q+Δ C t/2,
N_J=Tr L_J=C+Δt.

Also y=y_2=C/(ab+Δ²/6), and yC≥4. Let y−e=min_J E(J), and F_J=N_J−yD_J. We have Σ_J F_J=0 because Σ_J N_J=3Tr L and Σ_J D_J=e_2(μ). On every pair F_J≥−eD_J≥−eb², since D_J≤b². It follows that F_J≤5eb²; for each complementary pair |F_J+F_{J^c}|≤4eb² and |F_J−F_{J^c}|≤6eb² (use the zero total sum and the individual lower bounds).

By the expressions for N and D,

(F_J+F_{J^c})/2=−yΔ²(q−1/6),
F_J−F_{J^c}=Δ(2−yC)t.

Consequently

|p_J−1/6|≤2eb²/(yΔ²)+3eb²/[Δ(yC−2)]≤8eb²/(yΔ²),

using yC−2≥yC/2 and Δ≤C.

The signed minors satisfy the Plücker relation w_{12}w_{34}−w_{13}w_{24}+w_{14}w_{23}=0 (expand the determinants). If all |p_J−1/6|<1/18, each of the three complementary product magnitudes is strictly between 1/9 and 2/9. No signed combination of three such positive magnitudes can vanish: a largest term is strictly less than 2/9 and the sum of the other two is strictly greater than 2/9. Hence at least one |p_J−1/6|≥1/18. The estimate above now implies e≥yΔ²/(144b²). Because this holds for every orientation P, maximizing the minimum trace error preserves the inequality, proving the claimed strict gap.

This also shows why equality cannot hold for every spectrum even though it holds at the boundary values k=1, n−1 and for single-outlier spectra. Determining the full worst-case ratio (and tight dependence on n,k,λ) remains open.
