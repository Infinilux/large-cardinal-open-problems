# Why two factors of ℓ−1 occur in a uniform hyperpath

David Galvin and Courtney Sharpe, [*Independent set sequence of some linear hypertrees*, Australasian Journal of Combinatorics 94 (2026), 93–121, p. 101, last paragraph of §1](https://academicweb.nd.edu/~dgalvin1/pdf/journal/linear-hyperpaths_J.pdf#page=9), know from their formula that $(\ell-1)^2$ divides the number of strong independent $k$-sets of an $n$-edge uniform linear hyperpath whenever $n,k,\ell\ge2$. They ask for a simple explanation. Here is a partition of the objects being counted into sets of exactly that size. The divisibility itself is **not** a new theorem.

Set $m=\ell-1$. Number the vertices $0,1,\ldots,nm$ along the path. Its edges are the **closed** integer intervals
\[
E_i=[(i-1)m,im]\cap\mathbb Z,\qquad 1\le i\le n .
\]
A set is strong independent if no two of its vertices occur in the same edge. Fix such a set $S=\{w_1<\cdots<w_k\}$, $k\ge2$. Record only the following:

* the largest index $i$ of an edge containing the first vertex $w_1$;
* the smallest index $j$ of an edge containing the last vertex $w_k$;
* the interior vertices $w_2,\dots,w_{k-1}$, in order (empty if $k=2$).

For ordered independent vertices, the last incident edge of the earlier vertex is strictly before the first incident edge of the later vertex: the index intervals are ordered and disjoint. In particular $i<j$, so $i<n$ and $j>1$.

How many sets share this record? The first vertex can be **any** integer in $[(i-1)m,im)$: these are exactly the vertices whose last incident edge is $E_i$. The last vertex can independently be **any** integer in $((j-1)m,jm]$: these are exactly the vertices whose first incident edge is $E_j$. Replacing the first vertex does not create a conflict, since all the later vertices use only edges strictly after $i$; replacing the last creates none for the symmetric reason. These choices also preserve the record, and there are no other choices. Thus each nonempty fibre has precisely $m\cdot m$ members. If no independent $k$-set exists, the count is zero, so the same divisibility holds. $\square$

Equivalently, advance the two endpoints independently, cyclically, in their respective half-open intervals. This is a free action of $(\mathbb Z/m\mathbb Z)^2$ on the independent $k$-sets. Nothing moves in the interior.

**Nonuniform refinement.** If the edge sizes are $s_1,\ldots,s_n\ge2$, let $h_0=0$, $h_i=\sum_{t=1}^i(s_t-1)$, and represent the $i$th edge by $[h_{i-1},h_i]$. Exactly the same partition gives fibres of size $(s_i-1)(s_j-1)$ with $i<j$. Hence the gcd of these pairwise products divides every strong independence number of a fixed size $k\ge2$ (that is, the **count** of such $k$-sets, not the maximum size). Already for two edges and $k=2$ this product is the exact count. This refinement does not require a regularity assumption beyond linear path incidence.

**Status.** Complete paper argument for the explanatory question, with no use of the enumerative formula and no claim of priority for the known divisibility. The authors' [preprint](https://arxiv.org/abs/2409.15555) also states the question.
