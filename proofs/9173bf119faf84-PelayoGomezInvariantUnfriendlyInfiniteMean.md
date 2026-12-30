# Finite average degree is necessary for the invariant unfriendly-colouring theorem

**Status:** complete paper proof, pending independent review.

**Source and scope.** José de Jesús Pelayo-Gómez, [*Unfriendly partitions of locally finite Borel graphs*, arXiv:2609.11919v1, §6.1](https://arxiv.org/html/2609.11919v1#S6.SS1) explicitly asks whether finite average degree is necessary in Theorem 1 of [Clinton T. Conley and Omer Tamuz, *Unfriendly colorings of graphs with finite average degree*, Proc. Lond. Math. Soc. 122 (2021), 229–233, DOI 10.1112/plms.12345](https://doi.org/10.1112/plms.12345). It is necessary: there is a closed, locally finite Borel graph carrying an invariant probability, with no measurable unfriendly colouring almost everywhere. The same example has finite degree moments of every order 0<p<1, and infinite average degree. No bounded-degree question is decided here.

The first-nonzero-coordinate forest and complete-bipartite fibre replacement are adapted from Pelayo-Gómez §§2–4. The invariant counting lift for the author's binary construction cannot be normalized (see his §4.3); his probability of finite average degree is only quasi-invariant. Our changes are growing finite alphabets, parity tests on finite blocks, and summable fibre weights.

## 1. The parity forest

Put bₖ=k+2 and Bₖ=∏_{j<k} bⱼ=(k+1)!. Let X consist of strings with infinitely many nonzero entries in ∏ₖ{0,…,bₖ−1}, equipped with the topology inherited from the product of discrete spaces and the uniform product measure μ. This is a conull Gδ subset, invariant under eventual equality. Finite-coordinate symbol permutations preserve both X and μ.

Let k(x) be the first nonzero coordinate. The parent P(x) changes that coordinate to zero; the edges of T are {x,P(x)}. A vertex at level k has exactly bⱼ−1 children of level j for every j<k, and no others: change its zero at j to a nonzero digit. Parent moves strictly increase level; a least-level vertex on any cycle would have two parents, impossible. Two strings are in the same component exactly when they are eventually equal: parent moves can erase the finitely many nonzero entries before their common tail. Each vertex has finitely many descendants, since they agree with it from its first nonzero coordinate onwards. Each parent edge separates off a finite component on its child side, so each tree has one end. The parent function is continuous (locally it performs a fixed coordinate substitution); its graph and converse are closed.

For eventually equal strings x,x', denote by π(x,x') the parity of the number of coordinates where their zero/nonzero statuses differ. This is additive modulo two, and equals one on edges of T. Consequently a proper two-colouring c of T on an eventual-equality-invariant subset satisfies c(x)≠c(x') exactly when π(x,x')=1 there.

Suppose such a colouring is μ-measurable on an invariant conull Borel set, and extend it by zero on the complement. For a finite block F of late coordinates, let τ_F swap symbols 0 and 1 at those coordinates and fix all other symbols and coordinates. This is a μ-preserving involution of X; it acts within components. At coordinate j∈F the zero/nonzero status changes with probability 2/bⱼ, independently across j. Therefore

    μ(π(x,τ_F x)=1) = (1−∏_{j∈F}(1−4/bⱼ))/2.

Choose F beyond any prescribed bound with all bⱼ≥4 and ∑_{j∈F}1/bⱼ≥1, using the divergent harmonic series. The product is then at most exp(−4), so the probability that the colour changes is at least (1−exp(−4))/2. On the other hand, for any ε>0, approximate c outside a set of measure ε by a colouring depending only on finitely many initial coordinates. This is possible by density of the finite cylinder algebra in the measure algebra, also for the completed measure. Every map τ_F supported beyond that initial segment fixes the approximation and preserves μ. It follows that the probability of changing the colour is at most 2ε, a contradiction.

## 2. Replacement with summable fibre sizes

Let sₖ=∑_{j<k}(bⱼ−1), εₖ=sₖ mod 2. Attach one leaf to each vertex x of level k with εₖ=1, obtaining T* on a subset of X×{0,1} (base tag zero, leaf tag one). The resulting degrees 1+sₖ+εₖ and 1 are odd. Each original vertex retains its former parent, and each leaf has its attachment vertex as parent.

Set aₖ=3^k√Bₖ. Assign multiplicity mₖ=2⌈aₖ⌉+1 to a base vertex at level k, and multiplicity one to a leaf. The mₖ are increasing odd integers and 2aₖ≤mₖ≤5aₖ. We claim that

    m_{k+1} > ∑_{j<k}(bⱼ−1)mⱼ + εₖ.                     (1)

For k=0 this is immediate. For k≥1 the backward ratios in bⱼaⱼ satisfy (b_{j−1}a_{j−1})/(bⱼaⱼ)=√b_{j−1}/(3bⱼ)≤1/3. The right-hand side is thus at most (15/2)b_{k−1}a_{k−1}+1. But m_{k+1}≥2a_{k+1}=18√(b_{k−1}bₖ)a_{k−1}≥18b_{k−1}a_{k−1}. This proves (1). The parent fibre of each base vertex (at level at least k+1) is larger than the sum of all its child fibre sizes; the same is automatic for a leaf.

Replace each vertex by its assigned number of copies. Join two copies in the graph G exactly when their base vertices are adjacent in T*, with no in-fibre edges. The vertex space Y is a clopen subset of X×{0,1}×ω (legality of a copy index is locally constant), hence zero-dimensional Polish. The graph is closed because edges of equal tag are pulled back from the closed base forest, and unequal-tag edges from equality of the X coordinates. Degrees are finite and odd: they are sums of odd multiplicities over an odd number of neighbouring fibres.

In an unfriendly colouring (each vertex has at least as many neighbours of the opposite colour as of its own), every fibre is monochromatic. Indeed, its vertices have the same odd-sized neighbourhood and must all choose the colour opposite its majority. By (1) the parent fibre alone is a strict majority of each neighbourhood, so the monochromatic fibre colours properly two-colour T*. Conversely a proper two-colouring of T* lifts to a proper, hence unfriendly, colouring of G. This argument applies without change to unions of connected components.

The connectedness classes of G consist of all legal copies over eventual-equality classes in X: each fibre connects via its nonempty parent fibre and every base edge becomes a complete bipartite graph. Agreement from coordinate N onwards, with arbitrary legal copy indices, defines a finite Borel equivalence relation; their increasing union is the connectedness relation, which is therefore hyperfinite. The components are bipartite and one-ended. Indeed, after removing finitely many vertices, remove additionally the finitely many fibres they meet. The unique infinite component of the base tree after deleting those fibres' vertices lifts to one infinite component. There are only finitely many other components of that deleted base tree by local finiteness, and all are finite, as are the deleted fibres.

## 3. The invariant probability and the obstruction

Let η be the sum of one copy of μ on every sheet (fixed tag and copy index) of Y, restricted to the respective legal domain. Then

    0 < η(Y)=∫ (m_{k(x)}+ε_{k(x)}) dμ(x) ≤ 1+∑ₖ mₖ/Bₖ < ∞,

since mₖ≤5·3^k√Bₖ and the ratio of successive terms in 3^k/√{(k+1)!} tends to zero. Normalize to the probability ν=η/η(Y).

Every finite product of coordinate permutations induces a measure-preserving partial bijection between any two fixed sheets, restricted to points legal in both source and target. These countably many maps cover the entire connectedness relation: any eventually equal strings can be joined by such a product, and any legal copies can be specified as the corresponding sheets. A Borel partial bijection whose graph is in that relation partitions into restrictions of the countable maps, using the first agreeing map at each point. The images of the restrictions are disjoint. Thus ν is invariant under all such bijections, and in particular is a measure-preserving graph probability in the sense of Conley–Tamuz. Saturation of a Borel null set is Borel and null, by the same countable family of maps. The probability is atomless and fully supported: each nonempty relatively open subset of a sheet contains a positive-measure cylinder.

If a ν-measurable colouring is unfriendly almost everywhere, remove the saturation of a Borel null set covering all failures. On the invariant conull remainder read the colour from base copy zero. Rigidity gives a proper two-colouring on an invariant conull subset of X; it is μ-measurable because the copy-zero sheet, pulled back to X, has measure μ/η(Y). This contradicts §1.

## 4. Degree moments

If the first two nonzero coordinates are k<ℓ, every base copy over the string has degree at least m_ℓ and less than 2m_ℓ, by (1). Moreover

    μ(first=k, second=ℓ) = (bₖ−1)(1−1/b_ℓ)/B_ℓ ≤ bₖ/B_ℓ.

Below ℓ, all coordinates except k must be zero; at k one chooses among bₖ−1 nonzero symbols; independently, the coordinate ℓ must be nonzero. The estimate for (1) also gives

    ∑_{k<ℓ} bₖmₖ ≤ (15/2)b_{ℓ−1}a_{ℓ−1} ≤ (5/4)√b_{ℓ−1}m_ℓ.

Here a_ℓ=3√b_{ℓ−1}a_{ℓ−1} and m_ℓ≥2a_ℓ. For 0<p<1, the base-sheet integral of degree to the power p is therefore bounded by a constant depending on p times

    ∑_{ℓ≥1} √b_{ℓ−1} m_ℓ^{1+p}/B_ℓ
      ≤ 5^{1+p} ∑_{ℓ≥1} √(ℓ+1) · 3^{(1+p)ℓ}/((ℓ+1)!)^{(1−p)/2} < ∞.

The ratio in the last series tends to zero. Since a leaf attached at a base vertex of level k has degree mₖ, the integral over leaf sheets is at most ∑ₖ mₖ^p/Bₖ, also finite.

For the first moment, use only terms with k=ℓ−1 in the base contribution. The joint probability is at least b_{ℓ−1}/(4B_ℓ), since b_{ℓ−1},b_ℓ≥2. Hence the η-integral is at least

    ∑_{ℓ≥1} b_{ℓ−1}m_{ℓ−1}m_ℓ/(4B_ℓ)
      ≥ ∑_{ℓ≥1} 3^{2ℓ−1}√b_{ℓ−1} = ∞.

Normalization preserves all these finite versus infinite integrals.

