# Complete mappings of infinite Rees matrix semigroups and failure of principal-factor necessity

**Candidate paper result for explicit subquestions of Araújo–Bentz–Cameron–Hendrey–Kinyon [Problem 15.2](https://arxiv.org/html/2608.25092v1#S15).** We work in ZFC. The broad problem asks for infinite regular, inverse and Rees (zero-)matrix semigroups and a principal-factor reduction. We completely settle infinite Rees matrix semigroups without zero, prove exact criteria in two cardinal-size regimes for Rees zero-matrix semigroups, and show the finite principal-factor equivalence fails even for infinite commutative Clifford semigroups. This does not classify all infinite regular/inverse or Rees zero-matrix semigroups.

A complete mapping of S is a bijection α:S→S such that θ(x)=xα(x) is also a bijection. For a semigroup with zero, α fixes zero: θ(0)=0, and if a nonzero element maps to zero then θ would not be injective. Thus all chosen products between nonzero elements must be nonzero.

## 1. Every infinite Rees matrix semigroup without zero has a complete mapping

Write S=M(G,I,Λ,P) with multiplication

    (i,g,λ)(j,h,μ) = (i,g p_{λj} h,μ),

where all entries of P are in G. If G is infinite, Bateman's theorem (cited in the original paper) gives a complete mapping f of G. Define

    α(i,g,λ) = (i,p_{λi}^{−1} f(g),λ).

On every fixed (i,λ)-fiber both α and its product map (i,g,λ)↦(i,g f(g),λ) are bijections. This is exactly the direct fiber argument of source Proposition 4.2 with no finiteness needed.

If G is finite and S is infinite, at least one of I,Λ is infinite. Partition one infinite index set into pairs, the other into singletons. The sets G×{pair}×{singleton}, with original positions of I and Λ respected, are disjoint finite Rees subsemigroups partitioning S. Their sandwich matrices can be arbitrary. Each normalizes by a Rees isomorphism (as in the source before Theorem 5.1); the cardinality product of its index sets is even. Hence each has a complete mapping by source Theorem 5.1(c). Taking their disjoint union gives complete mappings and product maps that preserve every block. This proves the claim for all infinite S in the specified family.

## 2. Infinite principal factors: sufficiency, not necessity

For any semigroup S, if every principal factor J^0 of a Green J-class has a complete mapping, then S does: the zero argument above makes each mapping restrict to J, with its selected products also in J. Choose these maps, one per class; their union and its product map are bijections of S. This is the sufficient half of source Theorem 4.4 and works unchanged in the infinite case under choice.

Its necessary half fails already for the commutative inverse semigroup
     
    S=Z×C₂,        (n,e)(m,f)=(min(n,m),e+f mod 2).

This is the strong semilattice (over the integer chain with min) of copies of C₂ with identity connecting homomorphisms, so it is also a Clifford semigroup. Define

    α(n,e)=(n+1+e, n mod 2).

For any target (m,f), the unique preimage is determined by e∈{0,1} satisfying m−1−e≡f mod 2, then n=m−1−e. Thus α is bijective. Its product map is

    θ(n,e)=(n,e+n mod 2),

since n+1+e>n, and is bijective as well. However every Green J-class consists of the two elements at a fixed integer n (the principal ideals are exactly the levels ≤n). Its principal factor is C₂ with zero adjoined. Such a factor has no complete mapping: zero must be fixed and on C₂ either permutation gives the two group products equal. This proves that one cannot simply carry the finite equivalence over to infinite semigroups.

## 3. Regular infinite Rees zero-matrix semigroups: a maximal group regime

Let now S=M^0(G,I,Λ,P), with zero and with some sandwich entries possibly zero. Write κ=max(|G|,|I|,|Λ|), assumed infinite. Regularity in this representation means every row and every column of P is nonzero somewhere. This condition is necessary for a complete mapping: an all-zero λ-row would make a nonzero x=(i,g,λ) have no nonzero product; an all-zero j-column would prevent a nonzero chosen α-image with first index j from giving a nonzero product.

If |G|=κ and P satisfies this support condition, there is always a complete mapping. We build a transversal by transfinite back-and-forth in the nonzero rows, columns and symbols of the multiplication table: select triples (x,y,xy) with each of the three positions distinct among all previously selected triples. Enumerate the κ elements and at each stage require the least enumerated element still missing in each position to be used in that position, adding at most three triples. Fewer than κ entries have been used at any stage, even for singular κ.

For an unused specified x=(i,g,λ), fix a j with p_{λj}≠0 and any μ, and vary h∈G in y=(j,h,μ). The y and xy candidates are each injective in h, so fewer than κ values are forbidden. For a specified y=(j,h,μ) similarly fix λ compatible with j and a first index i, and vary g to get κ injective pairs of candidates. For a specified symbol z=(i,k,μ), choose any fixed compatible (λ,j) and vary g with h=p_{λj}^{−1}g^{-1}k; both x=(i,g,λ) and y=(j,h,μ) are injective in g. This also supplies an unused pair. At the end we have a bijection between the rows and columns with distinct products covering all symbols, and then extend it by fixing zero. Thus in this regime regularity is sufficient and necessary.

## 4. A strictly dominant index regime

Suppose |Λ|=κ>max(|I|,|G|), and every row/column is nonzero somewhere as above. Write N(j)={λ∈Λ:p_{λj}≠0}. Then S has a complete mapping **if and only if** |N(j)|=κ for every j∈I.

Necessity: there are κ nonzero target elements of α with first index j. Their distinct preimages must have last index in N(j) to avoid zero products. If |N(j)|<κ their total number |I|·|G|·|N(j)| is <κ, a contradiction.

For sufficiency, put an auxiliary group structure on the index set I; any nonzero finite cardinal is the order of a cyclic group and any infinite cardinal is the size of a direct sum of that many copies of C₂. Write its product by concatenation for this paragraph. For each i∈I partition Λ into sets L_{ij} indexed by j∈I, each of size κ and contained in N(j). Such a partition exists by recursion over the κ pairs of demands (j,ξ) with ξ<κ: choose a previously unused neighbor of that column, then allot any remaining λ to a compatible column by nonempty rows. Also partition Λ into target blocks U_t of size κ indexed by t∈I, without any compatibility requirement.

For each fixed i,t put j=it. The source block {i}×G×L_{ij} must match onto the target block {j}×G×U_t and have products covering {i}×G×U_t. Partition L_{ij} and U_t into pairs and choose a bijection of their pair sets. For each matched pair {λ₁,λ₂}⊂L_{ij} and {μ₁,μ₂}⊂U_t, the local multiplication from rows (i,g,λ_l) and columns (j,h,μ_k) to products (i,g p_{λ_lj} h,μ_k) has the required transversal: after replacing g by g'=g p_{λ_lj}, and identifying the two row and two column indices with {1,2}, this is exactly the Cayley table of the right group M(G,{*},{1,2},all-1), with product (g',l)(h,k)=(g'h,k). If G is finite this right group has a complete mapping by source Theorem 5.1(c); if G is infinite use Section 1. Transform its transversal back under the three bijections. This produces the desired local bijection of rows to columns and all products.

Combine all pairs and all i,t. Every source occurs exactly once (the L_{ij} partition for fixed i, and t↦it is bijective); every output product block occurs exactly once (U_t partition for each i); every α-image block occurs exactly once because i↦it is bijective for fixed t. The union and zero fixed are the complete mapping. Interchanging left and right via the opposite semigroup yields the dual criterion whenever |I|=κ>max(|Λ|,|G|): every row must have κ compatible columns. To justify the duality explicitly, if α works for S, use α^{-1} on S^{op}; its product map y↦α^{-1}(y)y in S is θ(α^{-1}(y)), a bijection.

In the further case |I|=|Λ|=κ>|G|, a matching of size κ in the support bipartite graph is sufficient: the back-and-forth construction of Section 3 handles a specified x by varying μ over κ, a specified y by varying i over κ, and a specified product z=(i,k,μ) by varying a compatible (λ,j) over that matching with a fixed group coordinate g and h=p_{λj}^{−1}g^{-1}k. The candidates in each case are pairwise distinct in the two needed positions. A general necessary-and-sufficient criterion in the balanced-cardinal case is left open.

## Literature status

Problem 15.2 explicitly asks for this family and for the principal-factor reduction; the ordinary infinite-group theorem, normalization and finite Rees theorem are credited to the source and its references. WRS research/answer indexes, IIS actual search, TruReTuring full public index and Transoperability, ordinary academic/title/source/statement searches were checked; other subquestions 15.5 and 15.11 have prior public answers, not claimed here. No matching prior resolution of the nonzero infinite Rees question and principal-factor counterexample was found by these checks. The broad Problem 15.2 remains incomplete; only the fully specified nonzero subquestion is counted as a candidate new answer. External review and formalization pending.
