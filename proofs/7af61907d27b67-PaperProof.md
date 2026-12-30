# A thick recurrence obstruction inside every Banach-null set

**Status:** Complete candidate paper proof of Questions 7.5 and 7.6 of Pierre-Yves Bienvenu, John T. Griesmer, Anh N. Le, and Thái Hoàng Lê, *Intersective sets for sparse sets of integers*, Ergodic Theory and Dynamical Systems 45 (2025), 1370–1402, §7; [arXiv:2401.07758](https://arxiv.org/abs/2401.07758), [DOI:10.1017/etds.2024.73](https://doi.org/10.1017/etds.2024.73). This is an AI-assisted candidate proof, internally reviewed, not a peer-reviewed or Lean-verified result.

## 1. Statement

Write \(\mathbb N=\{1,2,\ldots\}\). For infinite \(E\subseteq\mathbb N\) put
\[
\overline d_E(A)=\limsup_{N\to\infty}\frac{|A\cap[1,N]|}{|E\cap[1,N]|}
\qquad(A\subseteq E).
\]
As in Definition 1.1 of the source, \(R\subseteq\mathbb N\) is \(E\)-intersective when \(R\cap(A-A)\ne\varnothing\) for every such \(A\) of positive upper relative density. Intersective means \(\mathbb N\)-intersective. A set is thick if it contains intervals of every finite length; a subset of \(\mathbb Z\) is syndetic if it has bounded gaps.

**Theorem.** Let \(E\subseteq\mathbb N\) be infinite and have zero upper Banach density. For every \(0<\varepsilon<1\) there are \(A\subseteq E\) and a thick \(R\subseteq\mathbb N\) with
\[
\overline d_E(A)>1-\varepsilon,\qquad R\cap(A-E)=\varnothing.
\]
In particular \(R\cap(A-A)=\varnothing\).

This answers Q7.5 negatively, including the near-full upper relative density strengthening suggested by the authors, and Q7.6 positively.

## 2. Correlation limits and small blocks

Extend \(\mathbf 1_E\) by zero outside positive integers. For \(H\ge1\) define
\[
m(H)=\sup_{a\in\mathbb Z}|E\cap[a,a+H)| .
\]
The assumption of zero upper Banach density is \(m(H)/H\to0\). For sufficiently large \(N\), let \(e_N=|E\cap[1,N]|>0\) and
\[
c_N(d)=\frac{1}{e_N}\sum_{x\in E\cap[1,N]}\mathbf 1_E(x-d)
\quad(d\in\mathbb N).
\]
Every \(c_N(d)\) lies in \([0,1]\). By successive subsequence extraction for each \(d\) and diagonalization, there is a strictly increasing sequence \(N_j\to\infty\) for which \(c_{N_j}(d)\to c(d)\) simultaneously for every fixed \(d\ge1\).

For every interval \(J\subseteq\mathbb N\) of \(H\) consecutive integers, finite summation gives
\[
\sum_{d\in J}c_N(d)
 =\frac1{e_N}\sum_{x\in E\cap[1,N]}|E\cap(x-J)|
 \le m(H),
\]
since \(x-J\) consists of \(H\) consecutive integers. Hence also \(\sum_{d\in J}c(d)\le m(H)\).

**Small-block claim.** For every integer \(M\ge0\), \(k\ge1\) and real \(\eta>0\), some interval \(B\) of \(k\) consecutive positive integers strictly above \(M\) satisfies \(\sum_{d\in B}c(d)<\eta\).

Indeed, choose an integer \(L\ge1\) so large that \(m(kL)<\eta L\), possible because \(m(kL)/(kL)\to0\). Partition \([M+1,M+kL]\) into \(L\) successive intervals of size \(k\). The sum over their union is at most \(m(kL)\), so at least one interval has sum less than \(\eta\).

## 3. Construction

Set \(M_0=0\). At stage \(k\ge1\), use the claim to select a length-\(k\) interval \(B_k\) with \(\min B_k>M_{k-1}\) and
\[
\sum_{d\in B_k}c(d)<\varepsilon 2^{-k-2}.
\]
Let \(D_k=\bigcup_{i=1}^k B_i\). These blocks are disjoint and
\[
\sum_{d\in D_k}c(d)<\varepsilon/4.
\]
Since \(D_k\) is finite, find \(M_k=N_{j_k}>\max B_k\) with
\[
\sum_{d\in D_k}c_{M_k}(d)<\varepsilon/2.
\]
The indices \(j_k\) can be chosen strictly increasing.

Define
\[
R=\bigcup_{k\ge1} B_k,\qquad
A=\{x\in E:\ \forall d\in R,\ x-d\notin E\}.
\]
The set \(R\) is thick. The definition of \(A\) directly gives \(R\cap(A-E)=\varnothing\): if \(d=x-y\in R\), \(x\in A\), \(y\in E\), then \(x-d=y\in E\), a contradiction.

For each \(k\), all later blocks \(B_i\) with \(i>k\) contain only integers larger than \(M_k\). Thus they cannot exclude any \(x\in E\cap[1,M_k]\), because \(x-d\le0\). Only the finitely many differences in \(D_k\) can exclude such an \(x\). By the union bound,
\[
\begin{aligned}
\frac{|(E\setminus A)\cap[1,M_k]|}{e_{M_k}}
&\le \sum_{d\in D_k}c_{M_k}(d)<\varepsilon/2.
\end{aligned}
\]
Consequently \(\overline d_E(A)\ge1-\varepsilon/2>1-\varepsilon\). This proves the theorem.

## 4. Consequences for both source questions

The existence of \(R\) disjoint from \(A-A\) means \(A-A\) has arbitrarily long gaps, so it is not syndetic. This contradicts the proposed property of \(E\) in Q7.5 for every infinite Banach-null \(E\).

To see that \(R\) is intersective, recall the elementary positive-upper-density difference-set fact. If \(S\subseteq\mathbb N\) has upper density \(\delta>0\), any finite family of pairwise disjoint translates \(S+h_i\), \(h_i\in\mathbb Z\), has size at most \(1/\delta\): along a subsequence attaining upper density \(\delta\), each translate has the same limiting density, since the endpoints change the count by at most \(2|h_i|\). Their disjoint union has density at most one. Greedily extend the family from \(h_1=0\) until it is maximal; the bound guarantees finite termination. Then every translate \(S+h\) intersects one of these translates, so \(h\in h_i+(S-S)\) for some \(i\). This proves \(\mathbb Z=F+(S-S)\) for finite \(F=\{h_i\}\), which is syndeticity. Since thick \(R\) meets every syndetic subset of \(\mathbb Z\), \(R\cap(S-S)\ne\varnothing\). Thus \(R\) is intersective. In contrast \(A\subseteq E\) has positive upper relative density and avoids \(R\) on its difference set; hence \(R\) is not \(E\)-intersective, settling Q7.6.

## 5. Scope and prior work

The proof uses a single common diagonal subsequence of finite correlations, averages those correlations over shift intervals, and only discards larger endpoints. The latter ensures later shifts do not disturb earlier density checkpoints. No pointwise relative correlation limit along the whole sequence, lower relative density bound, or rate estimate is assumed.

The source's Proposition 3.2(ii) supplies a Banach-null example in which every subset of upper relative density exactly 1 has difference set all of the integers. This rules out strengthening the theorem universally to upper relative density equal to 1. Our conclusion is separately for each prescribed epsilon. The thick set need not be thickly syndetic; the theorem does not settle the full extension of Theorem C nor Questions 7.1–7.4.

Priority check (2026-12-29): searched the exact title, authors, arXiv identifier, question numbers and mathematical terms on public indexes including arXiv, WRS, and Hexagon; found no matching complete earlier solution in those searches. The Hexagon search endpoint was not accessible directly; indexed results are not an exhaustive priority check. The related [Hexagon 2611.00782v1](https://hexagonmath.org/2611.00782v1) addresses recurring differences of an individual sparse set under sufficient hypotheses, not the quantified relative-density statement here. Novelty is not certified. 
