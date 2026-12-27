# Every semi-cosimplicial Hilbert space admits a normal extension

Candidate affirmative answer to Evans–Gohm–Köstler, [*Semi-Cosimplicial Hilbert Spaces with Isometric Coface Operators*, arXiv:2603.27373v2, §8 final question, p.26](https://arxiv.org/pdf/2603.27373v2#page=26). The paper proves the set version but leaves the Hilbert-space version open.

**Theorem.** Every SCH in the sense of Definitions 2.1–2.2 embeds isometrically as a sub-SCH of a normal SCH in the sense of Definition 6.4.

## 1. Extend the indexing order to the rationals

The coface identities mean that an SCH is an isometric functor from the category of finite linearly ordered sets and strictly increasing injections (including the empty set) to Hilbert spaces. More explicitly, attach H_{|A|−1} to a finite ordered set A; a strictly increasing injection is a composite of elementary coface injections, and the coface relations ensure the composite is independent of its expression.

Take all finite A⊆Q, given their inherited order, and form the Hilbert inductive limit L using the isometries associated with inclusions. Denote the canonical copy of H_{|A|−1} in L by H(A). The indexing directed set includes ∅, so H(∅) is H_{−1}. The finite-stage union is a dense linear subspace of L.

The group G=Aut(Q,<) acts unitarily on L. For g∈G, map H(A) to H(gA) via the order-preserving bijection A→gA (the canonically identical Hilbert spaces). The inductive-system compatibility is precisely functoriality of inclusions and these order isomorphisms, so this defines an isometry of the dense union and extends to L. Its inverse is the map for g⁻¹, yielding a unitary representation. Every pointwise stabilizer G_A acts trivially on H(A); since these stages are dense, the representation is strongly continuous in the pointwise convergence topology (for any vector approximate by a vector of a finite stage, and use unitarity to bound the difference).

## 2. The existing representation theorem

Apply Todor Tsankov, [*Unitary representations of oligomorphic groups*, arXiv:1101.2194v2, Theorem 4.2 and Corollary 5.4](https://arxiv.org/pdf/1101.2194v2#page=17): every continuous unitary representation of Aut(Q,<) is a Hilbert direct sum of the permutation representations ℓ²([Q]^r), r≥0, on the r-element subsets of Q. Here r=0 is the one-dimensional trivial representation. If the Hilbert space is not separable, decompose the representation into orthogonal cyclic invariant representations by maximality; each cyclic space is separable since G is separable and the orbit map is continuous. Apply the same result summand by summand and group the multiplicities. We obtain a G-equivariant unitary identification

L ≅ ⊕_{r≥0} (ℓ²([Q]^r) ⊗ M_r),

where M_r are Hilbert multiplicity spaces, and G only permutes the subset labels.

For a finite A⊆Q, the pointwise stabilizer G_A fixes each label B⊆A and has infinite orbit on every other finite label B: a point of B\A can be moved throughout its open rational interval between neighboring elements of A (or an unbounded interval), for example fixing the other finitely many points of B. A square summable G_A-invariant vector is constant on these orbits and must vanish on the infinite ones. Its fixed-vector space is therefore exactly

L^{G_A} = ⊕_{B⊆A} M_|B|.

By construction H(A) is contained in this space.

## 3. The extension and its normality

For k≥−1, use the finite ordinals [k]={0,…,k} (empty for −1), and define K_k=⊕_{B⊆[k]} M_|B|. The preceding fixed-space characterization identifies K_k canonically via ordered relabeling with L^{G_A} for any chosen A of size k+1. In particular, taking a fixed increasing rational sequence q_0<q_1<⋯ and A_k={q_0,…,q_k}, we obtain isometric embeddings J_k:H_k→K_k from the canonical finite-stage inclusions.

For 0≤i≤k let ε_i:[k−1]→[k] be the injection skipping i. Define Δ_i^{(k)}:K_{k−1}→K_k by sending the component M_|B| at label B identically to the component at label ε_i(B). These isometries satisfy the coface identities by functoriality of relabeling.

For every elementary injection between A_{k−1} and A_k corresponding to ε_i, choose an increasing rational automorphism extending this finite partial map, which exists by homogeneity of (Q,<). Its action on H(A_{k−1}) followed by inclusion into H(A_k) is exactly the original coface by the construction of the limit. On the fixed-space decomposition it moves each label by that same finite injection, regardless of the extension chosen. Consequently J_k δ_i=Δ_i^{(k)} J_{k−1}. Renaming each K_k via the corresponding isometry of H_k and its orthogonal supplement gives a literal extension as in Definition 2.2.

To verify normality, use the precise source identity at level k≥0, 0≤i<j≤k+1:

Δ_{j−1}^{(k)} (Δ_i^{(k)})* = (Δ_i^{(k+1)})* Δ_j^{(k+1)}.

On a label B⊆[k], the left adjoint kills it if i∈B and otherwise reverses the skip-i relabeling. Since i<j, i∈ε_j(B) iff i∈B, the right side kills exactly the same labels. On the remaining labels, the usual injection identity ε_j ε_i=ε_i ε_{j−1} makes the two resulting relabelings identical. In either case the map on its multiplicity space is respectively zero or the identity. This works also for empty labels at k=0, hence proves the normal identity everywhere by Hilbert direct sum. The K's furnish the required normal extension. ∎

**Attribution and audit.** Tsankov's representation classification is an established theorem, not a new result claimed here. The new bridge is the rationally indexed inductive limit of the SCH and the fixed-vector support formula, which transfers the classification into the exact extension requested in §8. Original v2 source Definitions 2.1, 2.2, 6.4, §8 and Tsankov Corollary 5.4 were checked; the actual WRS paper/answer catalogs, TruReTuring full directory, repository ledgers and precise public source/Tsankov combination searches found no direct prior answer. Independent catalog Q4399 still lists the question as open. Candidate paper proof awaiting external review, not Lean verified.
