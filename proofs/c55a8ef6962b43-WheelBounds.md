# Two refinements for list strong rainbow connection of wheels

Partial results for [Problem 15](https://arxiv.org/pdf/2503.08964#page=11) in *List rainbow connection number of graphs* ([published version](https://doi.org/10.1016/j.dam.2026.04.007)). Both refinements are direct applications of known list-colouring theorems, not a solution of the full problem.

Let \(W_n\) have rim \(C_n\), and \(G_n=\overline{C_n^2}\). Proposition 14 of the original paper proves, for \(n\ge7\),
\[
\operatorname{src}_{\ell}(W_n)=\operatorname{ch}(G_n),
\qquad \chi(G_n)=\lceil n/3\rceil .
\]

## Exact value at n=10

Partition the rim into consecutive blocks of lengths \(3,3,2,2\). Each block is an independent set in \(G_{10}\), so \(G_{10}\) is a spanning subgraph of \(K_{3,3,2,2}\).

J. Zhu and X. Zhu's [classification of complete multipartite graphs with chromatic number k and order 2k+2](https://arxiv.org/abs/2201.02060) shows that for \(k=4\) the only non-4-choosable complete 4-partite graphs of order 10 are \(K_{3,3,3,1}\) and \(K_{4,2,2,2}\). Hence \(K_{3,3,2,2}\) is 4-choosable. Monotonicity under subgraphs and the ordinary chromatic lower bound yield
\[
\operatorname{src}_\ell(W_{10})=4.
\]

## An improved upper bound on one residue class

The general theorem of Noel, West, Wu and Zhu, [Beyond Ohba's Conjecture](https://arxiv.org/abs/1308.6739), gives
\[
\operatorname{ch}(G)\le
\max\{\chi(G),\lceil(|V(G)|+\chi(G)-1)/3\rceil\}.
\]
Consequently for every \(n\ge7\),
\[
\operatorname{src}_\ell(W_n)\le
\max\{\lceil n/3\rceil,\lceil(n+\lceil n/3\rceil-1)/3\rceil\}
=\begin{cases}
\lceil(4n-3)/9\rceil & n\equiv0\pmod3,\\
\lceil(4n-1)/9\rceil & n\equiv1\pmod3,\\
\lceil(4n-2)/9\rceil & n\equiv2\pmod3.
\end{cases}
\]
For the third residue class this improves the original paper's \(\lceil(4n+1)/9\rceil\) bound by one when \(n\equiv5\pmod9\) (in the range \(n\ge10\): \(14,23,32,\ldots\)). It has the same asymptotic constant.

The exact general wheel formula and Problem 28 remain open in this note. No claim of a novel underlying list-colouring theorem is made.
