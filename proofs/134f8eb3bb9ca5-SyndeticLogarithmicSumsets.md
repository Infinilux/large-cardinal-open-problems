# Syndetic sets with a logarithmic upper bound on the growth of sumsets

**Status:** complete paper-proof candidate for the explicit question following Theorem 1.8 (p. 4) of Joel Moreira and Leo Versteegen, *Growth rates for infinite sumsets in sets with positive density*, [arXiv:2612.30790v1](https://arxiv.org/abs/2612.30790). It also addresses the natural logarithmic-obstruction interpretation of Question 9.8 for every \(\delta<1\). The \(\delta=1\) case and other questions in that paper are not claimed. The argument is an application and extension of the probability estimates of Dahia–Marciano–Souza, not a claim to reprove or supersede their additive-combinatorial counting results.

## 1. Problem and theorem

For \(X\subseteq\mathbb N=\{1,2,\ldots\}\), write \(X(N)=|X\cap[1,N]|\), and write
\[
d_*(X)=\liminf_{N\to\infty}\inf_{a\geq0}
  \frac{|X\cap[a+1,a+N]|}{N}
\]
for its lower Banach density. Let \(B\oplus B=\{b+b':b,b'\in B,\ b\ne b'\}\). All logarithms are natural. In the convention of Moreira–Versteegen, a set is \(m\)-syndetic when every interval of \(m+1\) consecutive positive integers meets it (equivalently, \(A\cup(A-1)\cup\cdots\cup(A-m)=\mathbb N\), with the translates restricted to \(\mathbb N\)). Thus our main construction is 2-syndetic in their convention, and the variant of Section 5 is 1-syndetic.

Moreira–Versteegen's Theorem 1.8 bounds the smaller of the counting functions of the two summands by \(O((\log N)^2)\) in a syndetic set. Immediately after that theorem they explicitly ask whether the \(O(\log N)\) bound obtainable from their reference [3] for a random positive-density set can also be attained by a syndetic set. We prove that it can, even at arbitrarily high lower Banach density.

**Theorem.** Fix an integer \(q\geq2\) and put \(p=1-1/q\). There exists \(A\subseteq\mathbb N\) of lower Banach density \(p\), with no three consecutive integers outside \(A\), satisfying both of the following, simultaneously for every \(t\in\mathbb Z\).

1. If \(B,C\subseteq\mathbb N\) and \(B+C+t\subseteq A\), then
   \[
   \limsup_{N\to\infty}\frac{\min(B(N),C(N))}{\log N}
   \leq \frac{3}{\log(1/p)}.
   \]
2. If \(B\subseteq\mathbb N\) and \(B\oplus B+t\subseteq A\), then
   \[
   \limsup_{N\to\infty}\frac{B(N)}{\log N}
   \leq \frac{6}{\log(1/p)}.
   \]

There also exists a version with no two consecutive integers outside \(A\), and with lower Banach density at least any prescribed \(\delta<1\), with finite constants in these two inequalities (given in Section 5).

## 2. The probability estimate needed from the literature

Our input is Gabriel Dahia, João Pedro Marciano and Victor Souza, *Dense sets without large sumsets*, [arXiv:2607.15269](https://arxiv.org/abs/2607.15269), abbreviated DMS. The following version of the probability bound in their proof of Theorem 1.3 permits dependence between different element-inclusion indicators.

**Lemma (uniform containment bound).** Fix \(0<p<1\) and \(0<\gamma\leq1\). For each positive integer \(n\), let \(S_n\) be any random subset of \([1,n]\) such that
\[
 \mathbb P(F\subseteq S_n)\leq p^{|F|}
 \quad\text{for every }F\subseteq[1,n].                 \tag{1}
\]
No independence between the different \(S_n\) is required. Put
\[
 k=\left\lceil\frac{(3+\gamma)\log n}{\log(1/p)}\right\rceil.
\]
For all sufficiently large \(n\),
\[
 \mathbb P\bigl(\exists\, U,V\subseteq\mathbb N:\ 
     |U|,|V|\geq k,\ U+V\subseteq S_n\bigr)
 \leq 3 k^2 n^{-1/64}.                                \tag{2}
\]

**Proof.** Here are the exact places in the DMS proof where the distribution of the random set is used. This is important: we are not inferring (2) merely from an independence-specific theorem statement.

Use their Lemma 2.1, Corollary 3.3 and Lemma 4.1 with respective size regimes
\[
 |U+V|\leq Ck,\quad Ck<|U+V|<k(k+1)/2,\quad
 |U+V|\geq k(k+1)/2,
\]
where \(C\) is the deterministic constant chosen in Corollary 3.3. In each case the probabilistic step is an upper bound on the chance of containing a fixed finite set, followed by a union bound.

* **Small sumsets (Lemma 2.1).** The passage to \(\mathbb Z/P\mathbb Z\), with a prime \(P\geq 2n\) and the natural residue map, embeds \([1,n]\) injectively and preserves the relevant sum relations. The image of the random set still satisfies (1) for every finite subset of the cyclic group: sets outside the image have containment probability zero, and sets inside it correspond injectively to sets in \([1,n]\). The DMS applications of their Theorem 1.4, Proposition 2.2, Corollary 2.6 and the resulting progression count are deterministic. For each pair \((U,V)\) in the small-sum regime they obtain subsets \(U'\subseteq U,\ V'\subseteq V\), of cardinality at most \(\beta\sqrt{k}\) each, in one of the counted progressions; the fingerprint \(U'+V'\) obeys their size requirement (2.14). All eligible progressions and fingerprints can be enumerated before the random set is selected. Hence the union bound (2.15)–(2.16) uses only upper bounds of the form \(p^{|U'+V'|}\). Their subsequent inequalities (2.17)–(2.20) and the conclusion of Lemma 2.1 remain valid.
* **Intermediate sumsets (Corollary 3.3).** The deterministic enumeration in Theorem 3.1 counts distinct sumsets of each size \(m\). Multiplying each count by the upper bound \(p^m\) yields precisely the right-hand side of their union bound (3.12). The estimates (3.13)–(3.17) are numerical inequalities and are unchanged.
* **Large sumsets (Lemma 4.1).** The enumeration of pairs via Corollary 4.3, equation (4.2), is deterministic. The union bound in the proof of Lemma 4.1 again weights a pair having sumset size \(m\) by \(p^m\). The subsequent numerical estimates are unchanged.

In particular, mutual independence of the individual membership indicators is unnecessary for any of these three estimates. Their density Chernoff bound later in the proof of Theorem 1.1 is not used.

For exact integrality in the formulas, set
\[
 p_n=\exp\!\left(-\frac{(3+\gamma)\log n}{k}\right).
\]
Then \(k=(3+\gamma)\log n/\log(1/p_n)\), \(p_n\geq p\), and \(p_n\to p\). Thus (1) holds with \(p_n\) on its right-hand side, and the DMS parameters are in their required fixed region \(n^{-\alpha}<p_n\leq1-c\) for large \(n\), with \(c=(1-p)/2>0\) and any fixed \(\alpha>0\). Apply the three estimates with \(p_n\), and with \(\gamma'=1+\gamma\) in the first two as in DMS Section 5. They give, respectively, \(2k n^{-\gamma'/64},\, k^2 n^{-2},\, k^2 n^{-2}\), hence their combined bound is at most \(3k^2n^{-1/64}\) for sufficiently large \(n\).

Finally, any \(U,V\) in the event in (2) contain \(k\)-element subsets to which the three estimates apply. Those subsets lie in \([1,n]\), since the summands are positive and their sumset is contained in \([1,n]\). This proves (2). \(\square\)

## 3. A dependent random set of exactly uniform block density

Partition \(\mathbb N\) into successive blocks
\[
 I_j=\{jq+1,\ldots,(j+1)q\},\qquad j=0,1,\ldots.
\]
Independently on each block choose a uniformly distributed point \(Z_j\in I_j\). Let
\(A=\mathbb N\setminus\{Z_j:j\geq0\}\).

Every full block has exactly \(q-1\) retained integers. For any interval of length \(N\), the discrepancy between the number of retained points and \(pN\) is bounded by \(2q\), since at most two incomplete blocks occur. Consequently, for every outcome \(d_*(A)=p\). Also, no three consecutive positive integers can all be omitted: each block has just one omission, and three consecutive integers meet at most two blocks when \(q\geq2\). Thus every outcome is syndetic.

For a finite \(F\subseteq\mathbb N\), put \(h_j=|F\cap I_j|\). Independence between blocks gives
\[
 \mathbb P(F\subseteq A)
 =\prod_{j:h_j>0}\left(1-\frac{h_j}{q}\right)
 \leq\prod_{j:h_j>0}\left(1-\frac1q\right)^{h_j}
 =p^{|F|}.                                             \tag{3}
\]
The inequality is Bernoulli's inequality \((1-1/q)^h\geq1-h/q\) for integer \(h\geq0\). Notice that there is generally dependence *inside* a block; (3) is exactly the one-sided estimate needed in the lemma.

For fixed \(t\in\mathbb Z\), define
\[
 S_{n,t}=\{u\in[1,n]:u+t\in A\}.
\]
If \(F+t\not\subseteq\mathbb N\), its containment event has probability zero; otherwise translation preserves its cardinality, so (3) proves (1) for \(S_{n,t}\).

## 4. Simultaneous almost-sure bounds

Fix a shift \(t\) and a rational \(0<\gamma\leq1\). Let \(n_j=2^{j+1}\) and
\[
 k_j=\left\lceil\frac{(3+\gamma)\log n_j}{\log(1/p)}\right\rceil .
\]
By the lemma, the probabilities that \(S_{n_j,t}\) contains a sumset of two sets of size \(k_j\) or larger have summable upper bounds \(3k_j^2 n_j^{-1/64}\). The first Borel–Cantelli lemma, which needs no independence between these events, shows that almost surely only finitely many occur. Take the intersection of these probability-one events over every \(t\in\mathbb Z\) and all rational \(0<\gamma\leq1\), a countable intersection. Fix a realization \(A\) in this intersection.

Suppose \(B+C+t\subseteq A\). For \(N=2^j\), the sumset of \(B\cap[1,N]\) and \(C\cap[1,N]\) lies in \([1,n_j]\) and is contained in \(S_{n_j,t}\). If both truncated sets had size at least \(k_j\), they would witness a forbidden event. For every sufficiently large \(j\), therefore,
\[
 \min(B(2^j),C(2^j)) < k_j.
\]
For \(2^{j-1}<N\leq2^j\), monotonicity of the two counting functions, together with
\(\log n_j/\log N\leq(j+1)/(j-1)\), yields
\[
 \limsup_{N\to\infty}
 \frac{\min(B(N),C(N))}{\log N}
 \leq\frac{3+\gamma}{\log(1/p)}.
\]
Letting rational \(\gamma\downarrow0\) proves the first assertion. The event that has been eliminated was an existential finite event, so the bound holds for **all** pairs \(B,C\), without taking an uncountable intersection over them.

For \(B\oplus B+t\subseteq A\), consider \(2^j\) and divide \(B\cap[1,2^j]\) into two disjoint parts whose sizes differ by at most one. Their cross sumset is contained in \(S_{n_j,t}\): disjointness ensures that summands in different parts are distinct. If \(B(2^j)\geq2k_j\), each part can be chosen to have at least \(k_j\) elements. Thus \(B(2^j)<2k_j\) eventually. The same dyadic interpolation and \(\gamma\downarrow0\) give the second assertion. This proves the theorem. \(\square\)

## 5. A version with no adjacent omissions

For every integer \(R\geq1\) we can instead take mutually independent random variables \(U_i\), \(i\in\mathbb Z\), each uniformly distributed on \([0,1]\). Omit from \(\mathbb N\) exactly those \(i\geq1\) for which \(U_i\) is the strict minimum of the \(2R+1\) variables with indices from \(i-R\) to \(i+R\), and call the resulting set \(A_R\).

Two such omissions cannot have positive distance at most \(R\), since each would belong to the other's comparison interval, demanding two opposite strict inequalities. Thus every interval of consecutive positive integers of length \(N\) has at most \(1+(N-1)/(R+1)\) omissions, so
\[
 d_*(A_R)\geq 1-\frac1{R+1}.
\]
In particular, every two consecutive positive integers meet \(A_R\).

Put \(L=2R+1\). For any finite set \(F\subseteq\mathbb N\), choose a residue class modulo \(L\) containing at least \(|F|/L\) points of \(F\). The determining intervals of those points are pairwise disjoint, hence their omission events are independent. Each point is omitted with probability \(1/L\) by symmetry of the continuous independent variables. Consequently
\[
 \mathbb P(F\subseteq A_R)\leq
 (1-1/L)^{|F|/L}=p_R^{|F|},\qquad
 p_R=(1-1/L)^{1/L}<1.
\]
Repeating Sections 2 and 4 with \(p_R\) establishes the same conclusions with constants \(3/\log(1/p_R)\) and \(6/\log(1/p_R)\). Given any \(\delta<1\), choose \(R\geq1\) with \(1-1/(R+1)\geq\delta\). This gives the asserted stronger syndeticity.

## 6. Scope of the answer

* The explicit question on p. 4 of Moreira–Versteegen is answered affirmatively, with a logarithmic rather than squared-logarithmic bound on the smaller summand, and even with a syndeticity constant of one in the source convention (no two consecutive omissions). This is the principal answer.
* In Question 9.8, the printed reference to (15) is ambiguous: (15) immediately above expresses a *lower* growth bound for \(B\) in terms of \(H\), rather than the logarithmic upper obstruction suggested by the comparison with Theorem 1.8. Under the latter natural interpretation, the theorem and Section 5 give the desired upper obstruction for every \(\delta<1\), simultaneously for all integer shifts. We do not treat a possible typographical error as an independent solved problem, and we do not claim an answer to the \(\delta=1\) case.
* The additive-combinatorial estimates are those of DMS; the contribution is their transfer to a negatively dependent block construction (or a finite-range local-minimum construction), and the simultaneous infinite-set consequence. No independence is assumed where only (1) is available.
* The original question's version, searches for the exact arXiv identifier and syndetic/logarithmic-sumset terms, and available public research-result indexes (including the publicly indexed Hexagon results) were checked before preparing this argument. An exhaustive live Hexagon catalogue check was not available in this round. No earlier matching answer to the explicit p. 4 question was located in those checks. This is a candidate paper proof, not peer-reviewed publication or a guarantee of priority. The source authors' result DMS is explicitly acknowledged throughout.

## References

1. J. Moreira and L. Versteegen, *Growth rates for infinite sumsets in sets with positive density*, arXiv:2612.30790v1, specifically Theorem 1.8, its following p. 4 discussion, and §9 Question 9.8. [PDF](https://arxiv.org/pdf/2612.30790v1).
2. G. Dahia, J. P. Marciano and V. Souza, *Dense sets without large sumsets*, arXiv:2607.15269, specifically Lemma 2.1, Corollary 3.3, Lemma 4.1 and the proof of Theorem 1.3. [PDF](https://arxiv.org/pdf/2607.15269).
