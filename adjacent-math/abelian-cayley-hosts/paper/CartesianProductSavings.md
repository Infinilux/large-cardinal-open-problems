# Arbitrarily large savings in Abelian Cayley hosts of Cartesian products

**Source:** Souop–Bitjoka, [Induced Embeddings of Graphs into Abelian Cayley Graphs](https://arxiv.org/html/2609.01486v3#S12), arXiv:2609.01486v3 (Dec. 9, 2026), §12 Problem 3, first question. Write η(G) for the smallest order of an Abelian group admitting a Cayley graph with G as an induced subgraph. Theorem 18 gives the product upper bound η(G□H)≤η(G)η(H). We show its ratio to the optimum can be arbitrarily large, even with equal connected factors.

For any odd prime p, any two graphs G,H with at most p vertices have injective vertex labels in F_p. Define
```
φ(u,v)=(u,v,u²+v²) ∈ F_p³.
```
Take as connection set all differences between labels of actual Cartesian edges (include both signs). A label difference between two distinct product vertices with both first coordinates changed has both first two components nonzero and therefore is not an edge difference. If only the first coordinate changes, write the difference as (a,0,b) with a=u'−u≠0, b=u'²−u²=a(u'+u). It determines u'+u=b/a and u'−u=a, hence the ordered pair (u,u') uniquely because p is odd. Such a difference is in the connection set if and only if uu' is an edge in G. The same applies if only the second coordinate changes. Thus φ induces precisely G□H in a Cayley graph of F_p³, giving η(G□H)≤p³.

For completeness, for all sufficiently large primes p there is a p-vertex graph G_p with η(G_p)>p²/4, by the classical Babai–Sós counting method (also source Proposition 24). Here is a simple count: for each N≤p²/4, an Abelian group of order N is specified up to isomorphism by a list of at most log₂ N nontrivial cyclic factors ≤N, so there are at most (1+log₂ N)N^{log₂ N} possible types. Each has at most 2^N choices of connection set and N^p label maps. Summing over N≤p²/4 bounds the number of induced labeled p-vertex graphs by 2^{p²/4+O(p log p)}. This is negligible compared with 2^{p(p−1)/2}; almost all labeled graphs are connected, so G_p may be taken connected. Apply the construction to G_p□G_p:
```
η(G_p□G_p)/(η(G_p)²) ≤ p³/(p²/4)² = 16/p → 0.
```
This completely answers the first explicit question of Problem 3 in the affirmative. More generally for k factors the label (u_1,...,u_k,Σu_i²) in F_p^{k+1} gives the same edge-test argument and savings ratio O(p^{1−k}). The separate equality-classification question is left open.

**Prior work:** The classical quadratic counting bound (Babai–Sós 1985) and the source's product bound are credited. The new step is the shared quadratic coordinate that certifies all coordinate-edge differences. The current source version, subsequent author paper arXiv:2611.38607 (which treats specific grid/factor examples), ordinary author/title and actual WRS/TR/Transoperability/Omega/aiXiv/Hexagon/IIS/Luminary searches on 2026-12-27 found no direct prior asymptotic product-ratio answer. Candidate proof pending external review; no absolute priority claim.