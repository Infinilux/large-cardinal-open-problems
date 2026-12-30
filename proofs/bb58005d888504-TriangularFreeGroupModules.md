# Triangular maximal-growth modules over free group algebras

**Candidate complete positive answer to Open Problem 5** of Bahturin–Olshanskii, [*Actions of Maximal Growth*, arXiv:0901.0566, Theorem 4 and Open Problem 5 pp.37–38](https://arxiv.org/pdf/0901.0566#page=38), [Proc. London Math. Soc. 101 (2010), DOI 10.1112/plms/pdp047](https://doi.org/10.1112/plms/pdp047). Work over any infinite field k and free rank r>1. We reproduce all five conditions of the original Theorem 4 in the free-group-algebra setting. Paper proof, external review pending.

## 1. Prefix tree of positive density, with finite generator lines

Let F_r have free generators x_1,...,x_r and reduced-word rooted tree. Boundary cylinders of a reduced word w of length n≥1 have uniform measure (2r)^{-1}(2r−1)^{1−n}. Enumerate all pairs (w,i) where w is the empty word or its last letter is not x_i^{±1}. For the j-th pair choose L(w,i)≥1 so large that the two cylinders with prefixes w x_i^{L(w,i)+1}, w x_i^{−L(w,i)−1} together have measure less than 2^{−j−2} (index j≥1). Remove all these prefixes and their descendants from the finite word tree; let T be the remaining prefix-closed rooted tree. At least 3/4 of the boundary measure remains. In particular at each depth n≥1 at least (3/4)2r(2r−1)^{n−1} of the vertices survive: the union of the cylinders of the surviving vertices contains the surviving boundary.

For fixed i, the words of T partition into disjoint finite i-lines
{w x_i^s : −L(w,i)≤s≤L(w,i)}
where w∈T is empty or ends in a letter other than x_i^{±1}. Indeed, a cut-prefix along such a pure run after w must be an i-cut with this very root; cuts before w cannot occur because w survives. The root w is the unique shortest word on the line; its other members at offsets ±s have depth |w|+s.

## 2. Invertible triangular actions

Take M to be the k-vector space with basis e_w, w∈T. Order the basis by increasing reduced-word length and any fixed tie rule, indexed e_1,e_2,... with e_1 the root. Fix, for each i, a sequence of pairwise distinct nonzero scalars α_{i,j} in k.

On an i-line of length 2L+1, list its words in the induced global basis order, with indices j_0,...,j_{2L}. Use the finite-dimensional vector space
A_line=k[z,z^{-1}]/∏_{h=0}^{2L}(z−α_{i,j_h}).
Put
u_q=z^{−floor(q/2)} ∏_{h<q}(z−α_{i,j_h}),  0≤q≤2L.
The evaluation isomorphism at the distinct nonzero roots shows these vectors form a basis: u_q vanishes at the earlier q roots and is nonzero at the q-th root. The span of u_q,...,u_{2L} is exactly the space vanishing at the first q roots. It is invariant under both z and z^{-1}. On the one-dimensional successive quotient, those multiplications act by α_{i,j_q} and α_{i,j_q}^{−1} respectively.

Identify u_q with e_{j_q} on this line, and define right multiplication by x_i and x_i^{-1} through multiplication by z and z^{-1}. Do this on every i-line; they partition the basis, so both actions are inverse linear automorphisms. Since the group is free, these automorphisms define a right kF_r-module. The line order is inherited from the global order, so every basis-tail span E_j=span{e_j,e_{j+1},...} is invariant under every generator and inverse. This proves triangularity exactly as in Theorem 4, not merely triangularity for positive words.

## 3. Cyclic generation and maximal growth

For m≤L the first 2m+1 Newton-Laurent basis vectors on a line have Laurent exponents between −m and m and are independent. Thus they span precisely the image of span{z^s:−m≤s≤m}. Since u_0=1, every e_{w x_i^s} lies in the span of e_w x_i^t for |t|≤|s| (take m=|s|); they have the right depth bound.

Starting at the root, any surviving reduced word is built by successive signed runs, each starting on its line root. Induction on runs therefore shows e_w belongs to e_1·kB_{F_r}(|w|). This proves M cyclic, and, writing g(n)=dim(e_1·kB(n)), the density count yields g(n)≥(3/4)2r(2r−1)^{n−1} for n≥1. The opposite upper bound is the free-group ball size. Hence M has maximal growth in the paper's exact sense.

## 4. Residual intersection for every quotient

Write R=kF_r. For j≥1 define the algebra character χ_j:R→k by χ_j(x_i)=α_{i,j}; define Δ_j=ker χ_j. The diagonal-action calculation says E_j Δ_j⊂E_{j+1}; consequently
M_m=M Δ_1...Δ_m⊂E_{m+1}.

For any vector v∈E_{m+1}, only finitely many i=1 lines occur in its basis expansion. Under the evaluation description of each such line, the vector has zero coordinates at roots α_{1,j} with j≤m. Thus v is annihilated on the right by a polynomial in x_1 that is a product of factors x_1−α_{1,j} with j>m, using just the finitely many remaining roots of those lines. This applies to every element of M_m. In any quotient L=M/P, the same conclusion holds on L_m=L Δ_1...Δ_m because L_m is the image of M_m.

If v∈⋂_{m≥0} L_m, first choose a finite-root annihilating polynomial at m=0. Then choose m beyond every index of a root of this polynomial, and obtain another annihilating polynomial with only indices j>m. They are coprime because α_{1,j} are pairwise distinct. Bézout's identity in k[x_1] gives v=0. Thus ⋂_m L_m=0 for **every** quotient as required.

Each Δ_j is a finitely generated right ideal, generated by the x_i−α_{i,j}: subtract the scalar value from a word and expand telescopically starting with the leftmost letter, while for inverse letters use x_i^{-1}−α_{i,j}^{−1}=−α_{i,j}^{−1}(x_i−α_{i,j})x_i^{-1}. Each Δ_j is also two-sided and codimension one. Inductively the product I_m=Δ_1...Δ_m is finitely generated as a right ideal: if I_{m−1}=Σ a_l R then I_{m−1}Δ_m=Σ a_l Δ_m. Moreover I_{m−1}/I_m is a finitely generated module over R/Δ_m≅k, hence finite dimensional. Using the quotient exact sequence and induction shows R/I_m finite dimensional. As L is cyclic, L/L_m is a quotient of R/I_m, so finite dimensional. The preceding intersection result now establishes residual finite dimensionality of every L (including M).

## 5. One-dimensional simple sections

Let Q=N/P be a nonzero simple section of M; it embeds as a submodule of L=M/P. Since ⋂ L_m=0 and the L_m decrease, some Q∩L_m is zero. Take the least such m≥1. Simplicity gives Q⊆L_{m−1}, so Q Δ_m⊂Q∩L_m=0. Thus Q is a simple module over R/Δ_m≅k, necessarily one-dimensional.

All five original properties (maximal growth, triangularity, quotient residual intersection, residual finiteness of every quotient, and one-dimensional simple sections) are proved simultaneously over the free group algebra. No finiteness of the field or specialization to characteristic zero is needed apart from the original infinite-field assumption.

## Source and priority

Theorem 4 and P5 were checked in the original preprint. The 2010 formal publication metadata was confirmed; typeset final full text was not available. Bahturin's 2012 Ischia lecture slides (author's public PDF) include free-group-algebra maximal-growth modules but no triangular/residually finite quotient construction of this kind. Author publication lists, WRS, IIS, Transoperability, TruReTuring, Luminary, direct title and problem phrase searches, and targeted aiXiv/Hexagon/GitHub checks did not reveal the precise same answer. Bounded search only; external review and priority verification remain open.
