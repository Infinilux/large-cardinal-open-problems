# Complete mappings of countable and limit-cardinal Rees zero-matrix semigroups

**Status:** complete subclass result for Araújo–Bentz–Cameron–Hendrey–Kinyon, [Complete Mappings of Semigroups, Problem 15.2](https://arxiv.org/html/2608.25092v1#S15), not a complete solution of the question for all infinite semigroups. Work in ZFC. The earlier [Infinite Rees note](InfiniteReesAndPrincipalFactors.md) proves the positive large-matching direction and the unequal-cardinality cases. Below a cardinal obstruction gives the missing converse at every infinite limit cardinal (including ℵ₀), and hence a classification of all countable infinite Rees zero-matrix semigroups.

Let \(G\) be a group, \(I,L\) nonempty index sets, and \(P=(p_{\ell j})_{\ell\in L,j\in I}\) a matrix with entries in \(G\cup\{0\}\). Let \(S=M^0(G,I,L,P)\): the nonzero elements are \((i,g,\ell)\), and
\[
(i,g,\ell)(j,h,m) = (i,gp_{\ell j}h,m)
\]
if \(p_{\ell j}\ne0\), and zero otherwise. A complete mapping is a permutation \(a\) of \(S\) for which \(x\mapsto xa(x)\) is also a permutation. The support graph has vertex classes \(L,I\) and edges \(\ell j\) when \(p_{\ell j}\ne0\). Write \(g=|G|\).

## 1. A cardinal obstruction from a vertex cover

**Lemma.** Suppose \(|L|=|I|=\kappa\) is infinite, \(g<\kappa\), and \(A\subseteq L,B\subseteq I\) form a vertex cover of the support graph. If \(S\) has a complete mapping, then

* when \(g,|A|,|B|\) are finite, this is impossible;
* more generally, if \(\tau=\max(\aleph_0,g,|A|,|B|)<\kappa\), then \(\kappa\le\tau^+\).

**Proof.** A complete mapping must fix zero: the product of zero with its image is zero, so no nonzero source may map to zero. Each of the \(g\) products in a fixed outer cell \((i,m)\) has a unique representation in the transversal, of the form
\[
(i,u,\ell)\cdot(j,v,m)=(i,k,m),\quad p_{\ell j}\ne0.
\]
For each representation, either \(\ell\in A\) (call it row-paid) or \(j\in B\) (call it column-paid), assigning ties to the row. In a fixed row index \(i\), at most \(g|A|\) representations are row-paid: their actual first factors must be distinct. Likewise for any fixed last index \(m\), at most \(g|B|\) representations are column-paid, because their actual second factors must be distinct. These bounds hold on any restriction of the outer-cell grid.

If all three cardinals are finite, choose \(n>|A|+|B|\) finite distinct indices on each side. The \(gn^2\) representations in these \(n^2\) cells cannot be paid for by at most \(gn(|A|+|B|)\) row- and column-paid representations. Contradiction.

For the second assertion, assume \(\kappa>\tau^+\) and choose a subset \(J\subseteq I\) of size \(\tau^+\). The union of the last indices of products paid for by these rows has cardinal at most \(\tau^+\cdot g|A|\le\tau^+\). Choose \(m\in L\) outside that union. In the cells \((i,m)\) for \(i\in J\), every representation is column-paid. In particular (using the product group element 1 in each cell), there are \(\tau^+\) distinct second factors with first coordinate in \(B\) and last coordinate \(m\). There are only \(g|B|\le\tau\) such elements. Contradiction. □

## 2. Balanced limit-cardinal case (exact criterion)

**Theorem.** Suppose \(\kappa=|I|=|L|\) is an infinite limit cardinal (meaning \(\aleph_0\) or a limit of smaller infinite cardinals), and \(g<\kappa\). Then \(S\) has a complete mapping if and only if

1. every row and column of \(P\) has a nonzero entry; and
2. the support graph has a matching of cardinality \(\kappa\).

**Necessity.** An empty row would give a nonzero first factor whose every product is zero. An empty column would give a nonzero second factor whose every product is zero. If no matching has size \(\kappa\), choose an inclusion-maximal matching by Zorn's lemma; its endpoints form a vertex cover \(A,B\), each of cardinality less than \(\kappa\). For \(\kappa=\aleph_0\) all of \(g,|A|,|B|\) are finite, contrary to Lemma 1. For an uncountable limit cardinal, \(\tau=\max(\aleph_0,g,|A|,|B|)<\kappa\) and \(\tau^+<\kappa\), again contrary to Lemma 1.

**Sufficiency (also valid at successor cardinals).** Here is the explicit argument from the earlier note, repeated for self-containment. Enumerate the nonzero elements of \(S\) in order type \(\kappa\). Construct the transversal triple by triple: at each stage use the next as yet unused element as a first factor, then as a second factor, then as a product (skipping any already used). For each step there are fewer than \(\kappa\) used elements in each position. For specified first factor \((i,u,\ell)\), choose one compatible \(j\) and fixed \(v\), vary \(m\) over \(L\); the proposed second factors and products are each pairwise distinct. For a specified second factor, use a compatible \(\ell\) and fixed \(u\), varying \(i\) over \(I\). For a specified product \((i,k,m)\), vary \((\ell,j)\) over a matching of size \(\kappa\), use \(u=1\) and \(v=p_{\ell j}^{-1}k\); the first and second factors are each pairwise distinct because the matching has distinct endpoints. At a stage below initial ordinal \(\kappa\), fewer than \(\kappa\) candidates are forbidden in the other positions, so each required extension exists. This works even when \(\kappa\) is singular: each individual stage has cardinality strictly smaller than \(\kappa\), and only finitely many choices are made per stage. The resulting transversal covers every nonzero element in each position, and adjoining the triple \((0,0,0)\) completes the mapping. □

## 3. Classification of every countably infinite Rees zero-matrix semigroup

Combining the theorem with the previously proved dominant regimes in [the earlier note, §§3–4](InfiniteReesAndPrincipalFactors.md), take nonempty at most countable \(G,I,L\), at least one infinite. The following disjoint cases are exhaustive; each first requires nonempty support rows and columns.

| Cardinalities | Exact additional condition |
|---|---|
| \(G\) countably infinite | none |
| \(G,I\) finite and \(L\) infinite | each column of \(P\) has infinitely many nonzero entries |
| \(G,L\) finite and \(I\) infinite | each row of \(P\) has infinitely many nonzero entries |
| \(G\) finite, both \(I,L\) infinite | support graph has an infinite matching |

For the first three rows, the proofs in the earlier note use the transfinite transversal or an independent partition into pair-sized finite right-group blocks; no additional assumptions on the sandwich entries are required. The last row is Section 2 with \(\kappa=\aleph_0\). An equivalent condition in that row is that the support graph has no finite vertex cover: if there is no finite vertex cover, every finite matching can be extended by an edge disjoint from its endpoints, giving a countably infinite matching; conversely a finite cover cannot meet all edges of an infinite matching.

More generally the same classification (with 'infinite' replaced by cardinality \(\kappa\) in the relevant large index and matching conditions) handles a Rees zero-matrix semigroup of any infinite limit total cardinality \(\kappa\): if \(|G|=\kappa\) use the large group case, otherwise either one index strictly dominates or both have size \(\kappa\) and Section 2 applies. The balanced case of successor cardinality \(\kappa=\tau^+>\aleph_0\) with a smaller support matching can still require a different argument; the vertex-cover obstruction alone does not settle it. The classification for general infinite inverse or regular semigroups is also not claimed.

## Provenance and literature check

Problem 15.2 in arXiv v1 (25 August 2026) explicitly asks for necessary and sufficient conditions for infinite Rees zero-matrix semigroups, among other classes. The equal-index, large-matching sufficiency and strict dominance cases were already in this repository. The new part is the vertex-cover counting converse and the limit-cardinal/countable classification it yields. Searches on 27 December 2026 for infinite/countable Rees complete mappings, matching criteria and Problem 15.2 (including WRS-indexed results) found the source and related semigroup work but no directly matching later classification. This is a bounded check, not a priority claim. The note is an AI-assisted paper argument, not peer reviewed or Lean-verified.
