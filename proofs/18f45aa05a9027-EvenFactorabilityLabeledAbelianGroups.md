# Labeled even factorability of finite abelian groups

**Source and scope.** McNulty's [*A juggler's dozen of easy problems*, §2, pp. 20–21](https://doi.org/10.1007/s00012-015-0333-4) ([author's full text](https://www.researchgate.net/publication/280590945_A_juggler%27s_dozen_of_easy_problems)) explicitly introduces the labeled counting convention and lists finite abelian groups among the test classes. The labeled version for this class has no limit. This supplements the [isomorphism-class count](EvenFactorabilityFiniteAbelianGroups.md), where the limit is \(1/2\). No priority claim is made.

**Theorem.** For each \(n\), count abelian group laws on the sets \([m]=\{1,\ldots,m\}\) for \(1\le m\le n\), and let \(R(n)\) be the fraction with an even number of directly indecomposable factors, counted with multiplicity. As the odd prime \(p\) tends to infinity,
\[
R(p)\longrightarrow0,\qquad R(2p)\longrightarrow1.
\]
In particular, the liminf is \(0\) and the limsup is \(1\).

**Proof.** Let \(a(m)\) be the number of abelian group isomorphism classes of order \(m\). The number \(L(m)\) of group laws on \([m]\) is
\[
L(m)=m!\sum_{\substack{[G]\ \mathrm{abelian}\\ |G|=m}}|\operatorname{Aut}(G)|^{-1}.
\]
Indeed, there are \(m!\) bijections from the underlying set of \(G\) to \([m]\), and each law is obtained by exactly \(|\operatorname{Aut}(G)|\) of them.

Write \(G=\prod_i C_{q_i^{e_i}}\) by the elementary-divisor theorem. We first bound the automorphism group from below by \(\sqrt{m/2}\). For any prime power \(q^e\ne2\), \(\varphi(q^e)\ge q^{e/2}\). For copies of \(C_2\), group all \(r\) such copies together, using \(\operatorname{GL}(r,2)\) as automorphisms on their product. When \(r\ge2\), choosing the columns of an invertible matrix gives \(|\operatorname{GL}(r,2)|=\prod_{j=0}^{r-1}(2^r-2^j)\ge2^{r(r-1)}\ge2^{r/2}\). When \(r=1\), the missing factor is only \(\sqrt2\). Thus the bound \(|\operatorname{Aut}(G)|\ge\sqrt{m/2}\) holds for every \(G\).

For completeness, \(a(m)=O(m^{1/4})\). If \(m=\prod_q q^{b_q}\), then \(a(m)=\prod_q P(b_q)\), with \(P(b)\) the partition number. For \(q\ge16\), \(P(b)\le 2^b\le q^{b/4}\) by counting ordered compositions. For each of the finitely many primes \(q<16\), the series \(\sum_{b\ge0}P(b)q^{-b/4}=\prod_{j\ge1}(1-q^{-j/4})^{-1}\) converges. Each term is bounded by that series, so multiplication over the small primes gives a constant independent of \(m\). It follows that \(L(m)=O(m!\,m^{-1/4})\).

The contribution of all smaller orders is \(o((n-1)!)\): the term \(m=n-1\) is \(O((n-1)!(n-1)^{-1/4})\), and the rest is \(O((n-2)!)\) since \(\sum_{m=1}^{k}m!\le 2k!\) for \(k\ge1\), by induction. At order \(n\) the cyclic group alone contributes \(n!/\varphi(n)\ge(n-1)!\). Hence the fraction of labeled objects at order exactly \(n\) tends to \(1\).

At order \(p\), the sole abelian isomorphism class is \(C_p\), with one indecomposable factor. At order \(2p\) for odd \(p\), the sole class is \(C_{2p}\cong C_2\times C_p\), with two. The smaller orders have asymptotically zero weight in each case, giving the two limits. \(\square\)
