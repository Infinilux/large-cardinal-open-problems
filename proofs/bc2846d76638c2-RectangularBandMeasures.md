# Almost translation invariance and rectangular-band ultrafilters

Candidate affirmative answer to Ashtab–Fernández-Bretón, [*Finitely additive measures on Z and additive combinatorics*, arXiv:2607.26522v1, Q5.2(1)](https://arxiv.org/pdf/2607.26522v1#page=17). We also answer (3) using the source's own Example 3.5 (not separately counted) and clarify the positive-measure case of (2).

## Q5.2(1): affirmative

Use the standard right-topological semigroup βZ and its smallest ideal. Its minimal left and right ideals meet in maximal groups, each with a unique idempotent. The idempotents in any fixed minimal right ideal form a right-zero semigroup: if p,q are such idempotents, p+q=q and q+p=p. There are at least two distinct minimal left ideals: choose disjoint thick subsets T₀,T₁ of Z (alternate intervals of lengths tending to infinity), whose closures each contain a left ideal. Indeed, thickness gives an ultrafilter u containing T−n for all n∈Z, so βZ+u⊆cl(T). Each such left ideal contains a minimal left ideal, and disjointness of the closures makes them distinct. Choose a single minimal right ideal and take its idempotents p,q at the intersections with these two minimal left ideals. They are distinct. These standard minimal ideal facts are in Hindman–Strauss, Algebra in the Stone–Čech Compactification, Chapter 1.

Identify p,q with their zero-one ultrafilter measures. Put μ=(p+q)/2 here and only here using **linear combination**, not semigroup addition. For every A⊆Z, the algebraic sum identities p+p=p, p+q=q, q+p=p, q+q=q imply that, along either outer ultrafilter p or q, the functions x↦p(A−x) and x↦q(A−x) equal p(A) and q(A), respectively, on a set belonging to that ultrafilter. (Use the source Definition 2.2, A∈r+s iff {x:A−x∈s}∈r.) Intersecting the two full sets for each outer ultrafilter shows

μ({x:μ(A−x)=μ(A)})=1.

Thus μ is almost translation invariant by Definition 4.1. Since p≠q there is A∈p\q, giving μ(A)=1/2, so μ is not an ultrafilter measure. Each idempotent ultrafilter maps to zero in the group Z/2Z under the continuous extension of parity, so μ(2Z)=1. It is not translation invariant. ∎

## Q5.2(3): affirmative, direct observation about Example 3.5

Take distinct idempotents p,q from one minimal left ideal, as used in the source's Example 3.5: p+q=p and q+p=q in the semigroup notation. The linear average μ=(p+q)/2 is idempotent by the source. For A∈p\q, μ(A)=1/2. The same sum formulas imply μ(A−x)=1 for p-almost every x and μ(A−x)=0 for q-almost every x. Therefore μ({x:μ(A−x)=1/2})=0, witnessing failure of almost translation invariance. This uses the already published specific construction and is conservatively not counted as an independent new result.

## Q5.2(2): positive measures only

If μ is a positive bounded finitely additive measure satisfying the stated ATI equation, then μ(Z)=1, by taking A empty. A set of μ-measure one has null complement, so bounded-function integration ignores that complement. Thus (μ*μ)(A)=∫μ(A−x)dμ(x)=μ(A) for every A. Every positive ATI measure is idempotent. Similarly every translation-invariant probability measure is idempotent; the calculation in source §4 mistakenly squares μ(A) rather than multiplying by μ(Z)=1. The source allows arbitrary signed measures, and a signed-null subset need not be variation-null. No full signed answer to (2) is claimed.

**Audit:** source v1 pp.17 and §§2–4 verified; actual WRS paper/answer full catalogs and TR directory had no matches for source ID, author, or title; public exact source searches found no direct prior for (1). Standard semigroup facts and source Example 3.5 explicitly credited. Paper candidate awaiting review; no Lean claim.
