# Dichromatic growth for arbitrary ILTO generating sequences

**Source and scope.** A. Bonato, M. Carr, K. Chaudhary, T. G. Marbach and T. Mishura, [The Iterated Local Transitivity Model for oriented graphs, arXiv:2611.03843v1](https://arxiv.org/html/2611.03843v1#S5), §5, p. 28, asks for the asymptotic growth of the dichromatic number along general generating sequences with infinite support. The authors establish the consecutive-zero case in Theorems 40–41. The result below answers the general-sequence growth question at the same order-of-growth precision. It does not answer the separate subsequent question about convergence of the normalized all-zero ratio.

## Theorem

Let \(G_0\) be any nonempty finite simple oriented graph, and let \(s(1),\dots,s(t)\in\{0,1\}\) specify its ILTO graph \(G_t\). Set \(z=|\{i\le t:s(i)=0\}|\), \(k=\lfloor z/2\rfloor\), and \(r=z-2k\). Then
\[
 \left\lceil \frac{2^z}{\sqrt{3\cdot 2^z-2}}\right\rceil
 \ \le \ \vec\chi(G_t)\ \le\
 2^r(2^{k+1}-1)\vec\chi(G_0).
\]
In particular, uniformly over all generating words,
\[
 \vec\chi(G_t)=\Theta_{G_0}(2^{z/2}).
\]
The theorem also covers words with finitely many zeros and disconnected initial graphs.

## Proof

Label every vertex uniquely by \((v,b)\), where \(v\in V(G_0)\) and \(b\in\{0,1\}^t\) is its parent (0) or clone (1) history. The ILTO rules preserve an existing arc when neither or exactly one endpoint is cloned. When both endpoints are cloned, they preserve it in a 1-step and reverse it in a 0-step. A vertex and its own clone have the arc from clone to parent in either step. Distinct nonadjacent vertices have no arcs between their corresponding descendants.

For the lower bound, restrict to histories with \(b_i=0\) at every 1-step, maintaining all other histories. At each skipped 1-step the surviving vertices are precisely the old ones, with their induced graph unchanged. At each 0-step their two sets of descendants induce exactly the 0-step construction. Hence the induced subgraph is the graph obtained using \(z\) successive 0-steps. The source's Theorem 41 (or, equivalently, its all-zero induced tournament obtained from a single initial vertex) gives the lower bound. For \(z=0\) the same bound is 1, automatic.

For the upper bound, write the subsequence of \(b\) in the zero-step coordinates as
\[
 x=(p_1,q_1,\dots,p_k,q_k,e),
\]
with \(p,q\in\mathbb F_2^k\) and \(e\in\mathbb F_2^r\). Classify \(x\) by
\[
 d=p+q,\quad h=d\cdot p,\quad e.
\]
There are at most \(2^r(2^{k+1}-1)\) classes since the \(d=0\) class has only \(h=0\). For two strings in the same class, with corresponding paired coordinates \(p,q=p+d\) and \(P,Q=P+d\), the dot product is constant, even if the strings are equal:
\[
 x\cdot y=p\cdot P+(p+d)\cdot(P+d)+e\cdot e
 =h+h+d\cdot d+e\cdot e=c.
\]
All arithmetic here is over \(\mathbb F_2\). This is a refinement of the constant-inner-product partition idea in the source's all-zero proof.

Take an optimal dicoloring of \(G_0\). Give \((v,b)\) the combined color of its initial vertex and the class of its zero-step history. We show every combined color is acyclic by ordering its vertices.

Different initial vertices \(u,v\) with the same initial color inherit the original arc direction, reversed precisely \(c\) times modulo two, by the cloning rules. If there was no arc there is still none. Order their entire descendant blocks by a topological ordering of the initial color class, reversed if \(c=1\). All arcs between blocks are thus forward.

Within a block for a single initial vertex, take two distinct histories \(b,b'\) of the same combined color. Let \(i\) be their first differing position, and \(P=b\upharpoonright(i-1)=b'\upharpoonright(i-1)\). At that position the bit-1 child points to the bit-0 child. Only subsequent 0-steps where both histories choose 1 can reverse this arc. The parity of these reversals is
\[
 c-\sum_{\substack{j<i\\s(j)=0}}P_j
\]
because their common prefix contributes the displayed sum to the zero-step dot product, and the divergent position contributes zero if it is a zero-step. This parity depends only on their common prefix, not on the remaining bits. At each node \(P\) of the binary history trie put the branch 1 before branch 0 when that parity is zero, and put branch 0 before branch 1 otherwise. The induced lexicographic order of histories is a total order in which every arc between histories of this color points forward, by their first differing position. Restrict the order to histories actually present in the color class.

Concatenating these within-block orders according to the previously chosen order of initial vertices gives a topological order for the entire combined color class. The stated upper bound follows. Together with the lower bound it proves the theorem. \(\square\)

## Consequences and limits

For an infinite generating sequence with infinitely many zeros, it is the accumulated count of zeros, rather than their locations, that determines the growth exponent up to an additive constant in \(\log_2\vec\chi\). In the independent probabilistic variant mentioned in §5, if a step is zero with probability \(p\), then the strong law gives \(t^{-1}\log_2\vec\chi(G_t)\to p/2\) almost surely. Uniform two-sided bounds also give \(\mathbb E\vec\chi(G_t)=\Theta_{G_0}((1-p+p\sqrt2)^t)\). These are consequences of the same theorem, not extra counted problems.

## Provenance and checks

The original lower bound and consecutive-zero growth are credited to the source. The added argument handles arbitrary positions of 1-steps in the same color classes by a common-prefix dependent ordering. The exact general-sequence question remains stated open in the source v1, §5. Searches by the paper title, arXiv identifier and question phrasing, including the actual WRS public papers/answers indices and the TruReTuring detailed open-problems catalog, did not reveal a direct prior general-sequence solution at the time of this check. This is a candidate paper proof, not a claim of absolute priority or peer-reviewed validation.
