# A case-free classification for disconnected local antimagic bouquets

We address [Lau, Shiu, et al., *Complete characterization of disconnected one-point unions of cycles with local antimagic chromatic number 2*, Problem 4.2 and Conjecture 4.2](https://arxiv.org/pdf/2610.22808v2#page=24). The first result gives a numerical, necessary-and-sufficient test, not a list of separately analyzed cases. The second gives explicit infinite families, with both equal and unequal components, for every fixed \(d\ge2\).

The alternating label progressions and splitting ideas are already used in [Lau–Shiu, §§3–4](https://arxiv.org/pdf/2608.12817v4) and in the source paper for small component counts. The additional steps here are the general capacity list, the shape-only center equation, and the bounded-cut characterization. At \(d=3\) the isomorphic construction below specializes to the source paper’s A-1 family with its parameter \(l=3t\).

## 1. Classification

Use the paper's notation \(A_d\). A candidate graph consists of \(d\) disjoint bouquets of even cycles, each bouquet having at least two cycles. Let \(s_i\) and \(m_i\) be its cycle count and its total edge count, and let \(s=\sum_i s_i\), \(m=\sum_i m_i\). Set
\[
x=m+1,\qquad y=\frac{m(m+1)}{m-2s+2d},\qquad h=y-x,\qquad M=m/2.
\]
Reject unless \(y\) is integral and \(1\le h<m\). Make one capacity list as follows:

1. For each \(1\le j\le\min(h,M)\), make a bin of size \(1+\lfloor(M-j)/h\rfloor\) and terminal index \(b_j=j+h\lfloor(M-j)/h\rfloor\).
2. Whenever two distinct terminal indices sum to \(x-h\), merge their bins, adding the two sizes. These merges are disjoint.

Then the candidate is in \(A_d\) if and only if **both** of the following hold:
- \(h m_i/2=(s_i-1)y\) for every bouquet \(i\).
- The multiset of all half-cycle lengths can be partitioned into the bins of the capacity list with every bin exactly filled.

Both conditions involve only integers derived from the given cycle lengths. For fixed \(d\), one can also test the latter condition by at most \(d-1\) cuts of linearly ordered bins, and compare the multiset of piece sizes, without enumerating permutations of edge labels.

**Proof.** Lemma 1.1 of the cited paper forces the two vertex sums \(x,y\) and requires every bouquet center to have sum \(y\). At every sum-\(x\) degree-two vertex, the two labels are \(a,x-a\). Each edge has exactly one such end, so the sum-\(x\) pairs form the entire matching \(J=\{\{a,x-a\}:1\le a\le M\}\). Sum-\(y\) degree-two vertices can use only pairs of distinct labels summing to \(y\), which form a partial matching \(R\). When \(h\ge m\), we have \(y\ge2m+1\), so \(R\) is empty and no cycle of length at least four is possible.

For \(1\le h<m\), contract the \(J\) pairs, indexing each by its smaller label \(a\in[1,M]\). No pair of two smaller labels sums to \(y\). A smaller label \(a\) and a larger label \(x-b\) sum to \(y\) exactly if \(a=b+h\). These edges make precisely the chains of residue \(j\) in the first step of the list. Two larger labels \(x-a,x-b\) sum to \(y\) precisely when \(a+b=x-h\); they must be distinct, and the two indices must be terminal since each nonterminal larger label has already been paired with a smaller one. The additional edges thus match chain ends, giving paths with the listed capacities. In the original \(J\cup R\), each path begins and ends with a \(J\) edge.

Traversing a cycle from its center reads a path of labels beginning and ending with \(J\); the \(R\) edges are precisely those used at internal sum-\(y\) vertices. Consequently the labeling is equivalent to cutting the canonical paths at some \(R\) edges into blocks, each with \(r\ge2\) \(J\) pairs, then using each block for a cycle of length \(2r\). A block can be read as
\[
a,\ x-a,\ a+h,\ x-a-h,\ \ldots,\ a+(r-1)h,\ x-a-(r-1)h.
\]
Thus its contribution to the center is \(x-(r-1)h=y-rh\), independent of the path and the location of the block. Necessarily the sum of all such contributions at center \(i\) is \(s_i y-hm_i/2=y\). Conversely, any packing orders the blocks consecutively within each bin; choose the corresponding cuts and assign blocks of the prescribed sizes to the cycles of the given graph. The center equation now guarantees sum \(y\), the internal sums alternate \(x,y\), and all labels are used once. This proves the classification.

For the cut bound, the unmatched labels in \(R\) are \(1,\ldots,h\), with the additional label \(y/2\) exactly when \(y\) is even. This last possibility occurs exactly when \(h\) is odd, because \(x\) is odd. Thus the canonical path count is \(b=\lceil h/2\rceil\). Since \(h=2(s-d)(m+1)/(m-2(s-d))>2(s-d)\), any possible packing makes \(s-b\le d-1\) cuts. If \(s<b\), reject. Otherwise one can enumerate sets of exactly \(s-b\) cuts from at most \(m/2\) positions. This is polynomial in the size of the graph for fixed \(d\). \(\square\)


For generation, one need not scan arbitrary values of \(m\). Choose \(s\ge2d\), set \(u=s-d\), and choose \(a\in\{1,\ldots,2d\}\). Set \(h=2u+a\), \(m=2u(h+1)/a\), retaining only even integral \(m\) with \(h<m\). These exhaust possible parameters: \(h(m-2u)=2u(m+1)\) gives the formula with \(a=h-2u>0\), and the number of paths cannot exceed \(s\), so \(h\le2s\) and \(a\le2d\). Now use the capacity list, make exactly \(d-\lceil a/2\rceil\) cuts, discard pieces smaller than two, and group the resulting lengths into \(d\) bouquets satisfying the center equation and having at least two cycles each. This yields every member and only members of \(A_d\).

## 2. Two infinite types of families at every fixed component count

Fix \(d\ge2\) and let \(t\) run through positive integers. Set
\[
q=2dt+1,\quad h=2dq,\quad m=(q-1)(h+1),\quad
x=(q-1)h+q,\quad y=q(h+1).
\]
We will take \(s=dq\) total cycles; these parameters then satisfy the formula for \(y\) above since \(m-2s+2d=(q-1)(h+1-2d)\) and \(x=q(h+1-2d)\). Both \(x\) and \(y\) are odd. The canonical matching paths have exactly \(h/2=dq\) components. Starting at an unmatched label \(a\in[1,h]\), one follows \(a,x-a,a+h,x-a-h,\ldots\) until the next \(R\)-edge would leave the label set, i.e., until \(x-a-kh\in[1,h]\). The last index is \(k=\lfloor(x-a-1)/h\rfloor\), which is either \(q-2\) or \(q-1\) since \(1\le q<h\). Thus each path has \(q-1\) or \(q\) \(J\) pairs. The total \(m/2=(q-1)dq+dt\) shows that \(dt\) paths are long and \(d(q-t)\) are short.

Do not cut the paths. Each short cycle has length \(2(q-1)\) and endpoint sum \(h+q\), and each long cycle has length \(2q\) and endpoint sum \(q\). In the isomorphic-component construction, give each center \(q-t\) short cycles and \(t\) long cycles. The endpoint sum is
\[
(q-t)(h+q)+tq=q(h+1)=y,
\]
using \(th=q(q-1)\). These are indeed members of \(A_d\) by the same labeling argument.

More generally, fix any vector \((v_1,\ldots,v_d)\in\mathbb Z^d\) with sum zero. Give center \(i\) exactly \(q-t-v_i\) short cycles and \(t+(2d+1)v_i\) long cycles. These counts are positive for large enough \(t\); their totals are unchanged and \(h+q=(2d+1)q\) makes each endpoint sum remain \(y\). Hence the labeling works here too. Distinct coordinates give nonisomorphic components, and one may choose all coordinates distinct. Up to permuting coordinates, different vectors give different graph templates: at fixed \(d,t\) the individual component profiles recover the offsets, and different \(t\)'s are distinguished by the two cycle lengths. Infinitely many choices of unordered zero-sum vectors therefore yield infinitely many distinct parameterized families for fixed \(d\), including families with all components mutually nonisomorphic; the zero vector separately gives an infinite sequence with all components isomorphic. \(\square\)

In fact the number of nonisomorphic examples at a single size is unbounded for each fixed \(d\ge2\). Choose \(v_1,\ldots,v_{d-1}\) freely in \(\{0,\ldots,K\}\) and \(v_d=-\sum_{i<d}v_i\); then choose a common \(t>(2d+1)(d-1)K\). After quotienting by permutations there are at least \((K+1)^{d-1}/d!\) distinct graphs, all with the same \(d,s,m\) and the same vertex count \(m-s+d\).
