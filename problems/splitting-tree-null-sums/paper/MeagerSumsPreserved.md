# Every splitting tree has a subtree preserving all finite meager sums

**Source.** Marcin Michalski, Robert Rałowski and Szymon Żeberski, *On algebraic sums, trees and ideals in the Cantor space*, [arXiv:2405.13775v1, Problem 1](https://arxiv.org/pdf/2405.13775v1#page=4), APAL 177(6) (2026), [DOI 10.1016/j.apal.2026.103724](https://doi.org/10.1016/j.apal.2026.103724). We answer Problem 1 affirmatively, using an existing simultaneous mutual-genericity theorem for splitting trees.

## Theorem

For any meager \(F\subseteq 2^\omega\) and any splitting tree \(T\), there exists a splitting \(S\subseteq T\) such that \(F+n[S]\) is meager for every integer \(n\ge0\), where the addition is coordinatewise modulo two. In fact the subtree can be chosen to work simultaneously for any countable family of meager sets (by taking their union).

## Proof

Choose closed nowhere dense sets \(F_i\subseteq2^\omega\), \(i\in\omega\), covering \(F\). Put \(X=[T]\), a compact nonempty perfect space. For each \(i\in\omega\) and \(r\ge1\) consider the subset
\[
 R_{i,r}=\{(c,x_1,\ldots,x_r)\in 2^\omega\times X^r:
          c+x_1+\cdots+x_r\in F_i\}.
\]
It is closed by continuity of addition. It is nowhere dense: if a nonempty open product \(U\times V\) were contained in \(R_{i,r}\), fixing a tuple in \(V\) would give a nonempty open translate of \(U\) contained in \(F_i\), a contradiction. Thus the Kuratowski–Ulam theorem gives a comeager set of \(c\in2^\omega\) such that the section
\[
 R_{i,r,c}=\{(x_1,\ldots,x_r)\in X^r:c+x_1+\cdots+x_r\in F_i\}
\]
is nowhere dense in \(X^r\). These sections are also closed.

Intersect the comeager sets of good \(c\) over all \(i,r\), and remove \(\bigcup_iF_i\). Choose a countable dense sequence \((c_j)_{j\in\omega}\) in the resulting comeager set. For each \(i,j,r\), let
\[
 D_{i,j,r}=\{(s_1,\ldots,s_r)\in T^r:
   [T\upharpoonright s_1]\times\cdots\times[T\upharpoonright s_r]
   \ \cap R_{i,r,c_j}=\varnothing\}.
\]
Here \([T\upharpoonright s]\) is the clopen cylinder of branches extending \(s\). The set \(D_{i,j,r}\) is dense open in the poset \(T^r\) of tuples of finite tree nodes ordered by coordinatewise extension: the complement of the closed nowhere dense relation contains a nonempty basic subrectangle in every basic rectangle. Choose a countable suitable elementary submodel containing \(T\) and the countable sequence of these dense sets, and take its transitive collapse \(M\). Because the trees and dense subsets of \(T^r\) are built from finite sequences of natural numbers and are countable, the collapse preserves these objects, or equivalently one may work with their real codes in \(M\).

Apply Jonathan Schilhan's theorem: [Some combinatorial properties of splitting trees, Lemma 2.6](https://arxiv.org/pdf/2106.07511v1#page=4), which invokes [Tree forcing and hypergraphs, Proposition 4.16](https://arxiv.org/pdf/2009.06445v2#page=24) together with the splitting-forcing weight from Lemma 4.10. For a splitting tree \(T\) in a countable suitable transitive model \(M\), there is a single splitting subtree \(S\subseteq T\) such that every tuple of pairwise distinct branches of \(S\), of every finite length \(r\ge1\), is mutually Cohen generic over \(M\) for \(T^r\). The simultaneous quantification over lengths is explicit in the latter proof's Claim 4.17. We use this prior genericity theorem as stated.

For any \(i,j,r\) and pairwise distinct branches \(x_1,\ldots,x_r\) of \(S\), the tuple is generic and hence meets \(D_{i,j,r}\). It follows that
\[
 c_j+x_1+\cdots+x_r\notin F_i.
\]
For arbitrary repeated branches in a finite sum, cancel pairs of equal terms (the Cantor group has exponent two), reducing to a tuple of pairwise distinct branches, or the empty tuple. In the former case the displayed exclusion applies; in the latter case we chose \(c_j\notin F_i\).

Consequently, for every \(n\ge0\), \(c_j\notin F_i+n[S]\) for every \(i,j\). Each set \(F_i+n[S]\) is compact, since it is the continuous image of a finite product of compact sets. As it misses the fixed dense set of \(c_j\)'s, it is closed nowhere dense. Therefore
\[
 F+n[S]\subseteq\bigcup_{i\in\omega}(F_i+n[S])
\]
is meager for every \(n\). This proves the theorem and answers Problem 1. \(\square\)

## Scope and priority

The key splitting-tree thinning theorem is entirely due to Schilhan and is not a new proof in this note. The new application is to choose a single dense family of excluded translates by Kuratowski–Ulam and then use simultaneous genericity, taking care of repeated summands. The source paper and its authors' 2024 lecture material explicitly pose the sum question; the published 2026 abstract still describes the splitting-tree results as weaker than the analogous subtree results for other tree types. Actual public WRS/TruReTuring indices and source-specific searches did not identify a direct earlier answer to Problem 1. The separate null problem is addressed by [the negative example in this repository](NullSetAllSplittingSubtrees.md); the closed-null-generated ideal Problem 3 is not settled here.
