# Multiplicative-basis loci: exact dimensions, nonclosedness and two degeneration obstructions

Source: Kaygorodov–Khudoyberdiyev–Yusupov, [Algebras with a multiplicative basis: 2-dimensional algebras, embeddings, and open questions](https://arxiv.org/abs/2612.38449), Questions/Conjectures 2, 3, 9, 10. All algebras below are finite dimensional over C, with no associative assumption. We prove Conjecture 3, the N_q subquestion of Conjecture 2, and disprove Conjectures 9 and 10. We do not solve the remaining N_qm formula or general degeneration classification from Question 9. External review pending.

## 1. The dimensions in Conjecture 3

For a fixed multiplication-support type k(i,j), denote the vector space of structure constants aligned with that type by T_k: μ(e_i,e_j)=λ_{ij} e_{k(i,j)}. In the commutative/anticommutative versions use a symmetric support type on the unordered pairs and the corresponding coefficient symmetry (diagonal products zero in the anti case). The closure of the union of images of GL_n×T_k under change of basis is the locus in question. The source's Proposition 37 proves the upper bounds n²+dim T_k−n, by the free action on the domain of diagonal rescalings, namely

    general: 2n²−n,
    commutative: (3n²−n)/2,
    anticommutative: 3n(n−1)/2 (n>=3).

To attain these bounds it suffices to exhibit one support type and one μ in its parameter space for which the tangent map of the GL_n orbit, projected modulo T_k, has kernel exactly the diagonal matrices. Indeed the total differential at (I,μ) has image T_k plus the orbit derivatives
    δ_X μ(u,v)=Xμ(u,v)−μ(Xu,v)−μ(u,Xv).
Then rank =dim T_k+n²−n, a lower bound on the algebraic image dimension in characteristic zero. The off-support constraints below certify exactly this kernel, without numerical ranks.

### General and commutative cases

Choose any support type with k(i,i)=i, and choose μ(e_i,e_i)=e_i, all other products zero. For each a≠i, the e_a component of δ_X μ(e_i,e_i) is x_{ai}, since both subtraction terms are multiples of e_i. If all off-support components vanish then every off-diagonal x_{ai} is zero. Conversely every diagonal X yields an aligned differential (for every type), so the kernel is precisely the diagonal subspace. This proves the exact first two dimensions for all n.

### Anticommutative case

Use basis e_0,e_1,...,e_{n−1}. Take mutually distinct positive real α_i for i>0 and c_{ij}=1 for 0<i<j, extended antisymmetrically. Define
    μ(e_0,e_i)=α_i e_i,
    μ(e_i,e_j)=c_{ij}e_0   (i,j>0, i≠j),
with zero diagonal and reversed products determined by antisymmetry. This is a fixed allowed type.

From δ_X μ(e_0,e_i) being aligned with e_i, its e_a coefficient for a>0, a≠i gives
    (α_i−α_a)x_{ai}=0,
and its e_0 coefficient gives
    α_i x_{0i}−Σ_{b>0} c_{bi} x_{b0}=0.
Thus all off-diagonal entries within the strictly positive index block vanish.

For i,j>0 distinct, δ_X μ(e_i,e_j) must align with e_0. Its e_a coefficient for a>0 is
    c_{ij}x_{a0}−α_j x_{0i} 1_{a=j}+α_i x_{0j} 1_{a=i}.
When n>=4, choose i,j both different from a; c_{ij}≠0 implies x_{a0}=0 for every a>0. The preceding e_0 equations then give x_{0i}=0. When n=3 write c=c_{12}. The e_1 and e_2 equations for (i,j)=(1,2) are c x_{10}+α_1 x_{02}=0 and c x_{20}−α_2 x_{01}=0. The earlier e_0 equations give x_{02}=c x_{10}/α_2 and x_{01}=−c x_{20}/α_1. Substitution yields c(1+α_1/α_2)x_{10}=0 and c(1+α_2/α_1)x_{20}=0, hence both zero, and then all off-diagonals vanish as well. In both cases the kernel is exactly diagonal and the third dimension follows. For n=2 every anticommutative algebra has a multiplicative basis as observed in the source; its locus is the entire two-dimensional ambient space. The strict codimension for n>=4 is exactly n(n−1)(n−3)/2.

## 2. Nonclosedness of the general multiplicative-basis locus for all n>=2

The source's §1.5 constructs a two-dimensional degeneration from C(1,0), which has a multiplicative basis, to A=A1(1) with products v₁²=v₁+v₂ and v₁v₂=v₂, all others zero, which has no multiplicative basis by Corollary 15. It also satisfies A²=A. For every n>=2 add an (n−2)-dimensional zero algebra Z to both source and limit; the same original two-dimensional basis changes, extended by identity on Z, give the degeneration C(1,0)⊕Z→A⊕Z. The source has a multiplicative basis (combine independent bases).

The limit cannot have one. In any multiplicative basis each nonzero product is a scalar multiple of a basis vector. These products span (A⊕Z)²=A, so the basis vectors appearing as nonzero product lines lying inside A span A. Being independent, they constitute a basis of A, and every product of these vectors is again in A, either zero or a multiple of a basis vector lying in A. The resulting basis of A would be multiplicative, contradiction. Hence the locus itself is not closed for every n>=2. Combined with the dimensions above this proves all assertions of Conjecture 3 (closedness of the general locus and three dimension bounds).

## 3. N_q(n)=n+1: the first part of Conjecture 2

The source's Proposition 34 gives N_q(n)≤n+1 by adding a one-dimensional zero summand, and establishes the low-order values. For the reverse inequality at n>=4 (indeed n>=2) we show a generic n-dimensional algebra has no quasi-multiplicative basis.

Fix a hypothetical decomposition A=V⊕W with d=dim V≥1 and m=dim W=n−d≥1, with ordered basis e_i of W. By the definition, each product of two W basis vectors lies in V or in a designated W basis line. For each W basis vector e_i the maps e_i V and V e_i have images in designated W lines. Finally V V lies in V or a designated W line. There are only finitely many choices of these types for fixed d,m. The number of scalar parameters of a family with fixed decomposition and type is at most
    d m² + 2dm + d³.
This bounds W² by dimension d for each pair, W×V and V×W each by d free scalars per W basis vector, and V² by d times d². Now allow GL_n change of basis, and subtract the dimension d²+m of GL(V)×diagonal(W), which acts freely by joint changes of source bases and coefficients preserving the type and final output. The resulting locus has dimension at most
    d³+d m²+4dm+m²−m.
Its codimension in the n³-dimensional full structure space is at least
    m(3d²+2dm−4d+m²−m+1)>0.
For d=1 the parenthesis equals m²+m>0; for d>=2 it is immediately positive. There are finitely many dimensions and types, hence the union has smaller dimension. The omitted d=0 case is exactly ordinary multiplicative bases, already smaller by Section 1 for n>=2.

Therefore some n-dimensional algebra has no quasi-multiplicative basis, and cannot be a subalgebra of an n-dimensional algebra with one (an embedding at the same finite dimension is an isomorphism). So N_q(n)>n, and the upper bound proves N_q(n)=n+1 for every n>=2; for n=1 its known value is 1. No claim is made about N_qm.

## 4. Counterexample to Conjecture 9 (locus-closure inclusion)

The source's Example 13 gives the three-dimensional Lie algebra on h,x,y with [h,x]=x, [h,y]=x+y, [x,y]=0 and proves it has no quasi-multiplicative basis. Define the family A_t on the same vector space by [h,x]=x, [h,y]=x+(1+t)y, [x,y]=0 and antisymmetry. For t≠0 the vectors x and x+t y are independent eigenvectors under ad_h, with eigenvalues 1 and 1+t. Thus (h,x,x+t y) is a multiplicative basis of A_t. At t=0 the structure constants tend to those of Example 13, which has no quasi-multiplicative basis. This disproves the explicitly asserted containment of the Zariski closure of the multiplicative-basis locus in the quasi-multiplicative locus, already in dimension three. It is a degeneration of a family in the locus; the family members need not belong to one fixed isomorphism orbit, and we do not assert a single fixed-orbit degeneration from this argument. The general boundary classification asked in Question 9 remains open.

## 5. Counterexample to Conjecture 10

The strictly multiplicative n-dimensional algebras are represented by finitely many multiplication tables on n named basis vectors (deterministic magma products, and even if a zero product is allowed there are still finitely many). Each GL_n orbit closure has dimension at most n². The finite union of these closures has dimension at most n². But the closure of the full multiplicative-basis locus has dimension 2n²−n>n² for n>=2, by Section 1. Therefore the latter locus itself is not contained in the union of the former orbit closures; otherwise so would its closure. In fact a generic member of a maximum-dimensional fixed-type family in Section 1 is outside this finite union. Thus not every ordinary multiplicative-basis algebra is a same-dimension degeneration of a strictly multiplicative magma algebra. This disproves Conjecture 10 for every n>=2.

Each argument is algebraic or dimension-theoretic and holds for the full stated dimension ranges; no computational enumeration of multiplication tables or numerical Jacobian ranks is used.


## Literature correction (2026-12-27)

The renewed literature audit identified [Transoperability research #1372, 2026-12-26](https://www.transoperability.com/research/1372/) covering Q2 (N_q(n)=n+1), Q3 (dimensions and nonclosedness), and a stronger single-orbit nondegeneration formulation of Conjecture 9, with earlier work attributed there to P. Bijwe (2026-12-24). The three results in this file are retained as independent arguments and removed from the candidate new-answer count. Conjecture 10 is separately under priority audit.
