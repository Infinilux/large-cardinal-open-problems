# Higher-alphabet super-lumping spectra and the second-order spectral bound

**Candidate complete answer to the spectral-analysis branch of §5.2** of Andrew Lin, [*Super-lumping Markov chains*, arXiv:2612.39704v1](https://arxiv.org/html/2612.39704v1#S5.SS2). This is separate from the full characterization of reversible mixtures. We give the spectrum, a general eigenbasis construction in the reversible case, and exact second-order control of both spectral gaps.

Let V=R^k be real functions on a k-letter alphabet, L=R·1, and U=V/L. The source mixture representation is K_n=E[M^{⊗n}], for row-stochastic M. Since M fixes constants, it induces A on U. Define T_j=E[A^{⊗j}], S_j=E[Sym^j A], and T_0=S_0=1.

## 1. Invariant degree filtration and spectrum

In V^{⊗n}, let F_j be spanned by pure tensors with at least n−j factors in L, and F_{−1}=0. It is invariant under every M^{⊗n} and K_n. The graded quotient F_j/F_{j−1} is the direct sum of U^{⊗j} over the j-subsets of [n], with the constant tensor in the remaining slots; one can identify this by choosing any complement to L. The induced operator is T_j on every summand. Consequently, counting algebraic multiplicities,
```
χ(K_n;t)=∏_{j=0}^n χ(T_j;t)^{binom(n,j)}.
```
For the count chain, identify its function space with the S_n-invariant subspace. Finite-group averaging over R makes taking invariants exact, so the graded quotient consists of invariant vectors on the direct sum of j-subsets. A vector is determined by its value on one j-subset; the stabilizer invariants are Sym^j U. The induced action is S_j. Therefore
```
χ(K_n^count;t)=∏_{j=0}^n χ(S_j;t).
```
These identities require no reversibility.

For reversible K_n with a strictly positive stationary law (as in the source's Proposition 3.2), use the stationary inner product, averaging the measure over coordinate permutations if necessary. Each F_j is invariant under a self-adjoint operator, so its orthogonal difference F_j⊖F_{j−1} is invariant and isomorphic to the quotient. Diagonalize the quotient operator, lift an eigenbasis, and subtract the projection onto F_{j−1}. The resulting vectors form an eigenbasis in the orthogonal difference. The identical construction within the symmetric/count-function subspace gives a complete count eigenbasis, including coincident eigenvalues. This answers the explicit eigenbasis obstruction without assuming simultaneous eigenvectors for the random matrices.

## 2. Second-order domination

For every j≥2,
```
ρ(T_j) ≤ ρ(T_2) = ρ(S_2),
```
and ρ(S_2) is a nonnegative real eigenvalue of S_2.

Use the oscillation norm on U, ||[v]||=max_i v_i−min_i v_i. All A are nonexpanding for this norm. Products B=A_1...A_t of independent samples therefore have uniformly bounded Frobenius norm C_0 in any fixed basis, irrespective of t. Independence gives T_j^t=E[B^{⊗j}]. In Euclidean tensor norms,
```
||T_j^t|| ≤ E||B||_F^j ≤ C_0^(j−2) E||B||_F².
```
Identify the symmetric degree-two block S_2 with the operator L_2(C)=E[A C A^T] on real symmetric matrices. Then L_2^t(I)=E[B B^T], hence E||B||_F²=tr L_2^t(I)≤C_1||L_2^t||, for a dimension-dependent norm constant C_1. Gelfand's spectral radius formula gives ρ(T_j)≤ρ(L_2)=ρ(S_2). For j=2 the reverse inequality follows by restriction to the symmetric invariant subspace, proving equality.

Since L_2 preserves positive semidefinite matrices, its spectral radius is a nonnegative real eigenvalue. A short verification: perturb by ε tr(C)I, ε>0, normalize by trace on the compact convex trace-one PSD matrices, and apply Brouwer. The eigenmatrix is positive definite; its order-unit norm bounds the perturbed operator by its positive eigenvalue on all symmetric matrices, which is thus the spectral radius. Let ε→0; continuity of spectral radius and compactness of trace-one eigenmatrices give the asserted nonnegative eigenvalue, also when it is zero.

## 3. Exact gaps

For n≥2 the full and count chains both contain degree-one and degree-two blocks (S_1=T_1). Removing just the one copy of the constant eigenvalue 1 from their full spectra, all remaining absolute eigenvalues have maximum
max(ρ(T_1),ρ(T_2)).
This follows from the bounds just proved and attainment in S_2. The absolute gap is thus exactly 1−max(ρ(T_1),ρ(T_2)) for the full and count chains independently of n≥2. This convention gives zero if another eigenvalue of modulus one occurs, including repeated 1. In the reversible case the maximum remaining real eigenvalue is max(λ_max(T_1),ρ(T_2)); hence the ordinary gap is determined by the same two degrees. This is the multialphabet analogue of the binary eigenvalue monotonicity and gap results in Proposition 3.1.

## Source and priority

Checked current sole v1, §§3.1–3.2, Proposition 3.1–3.2, and the explicit §5.2 spectral and eigenbasis question. Relevant Crane–Lalley random-matrix mixing and binary Burnside spectra do not provide this general second-order characterization. The mixture representation, invariant filtration, finite-group symmetrization and finite-dimensional spectral facts are credited. Actual WRS paper/answer, TR/Trans/Omega, IIS, Luminary and source, author and phrase queries, including aiXiv/Hexagon/GitHub/TheoremDB, did not reveal a matching general result. Bounded priority audit, external review pending. We do not claim a full solution to the separate reversible-mixture classification or arbitrary mixing-time cutoff questions.
