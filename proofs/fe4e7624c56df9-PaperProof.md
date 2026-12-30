# The cofinality formula for productive ideals needs a Weak Fubini correction

**Source.** Jan Kraszewski, *Properties of ideals on the generalized Cantor spaces*, Journal of Symbolic Logic 66(3) (2001), 1303–1320, DOI [10.2307/2695108](https://doi.org/10.2307/2695108). The [author's manuscript, p. 8, question after Corollary 2.6](https://www.math.uni.wroc.pl/~kraszew/sources/papers/general9.pdf#page=8) asks whether the cofinality formula
\[
 \operatorname{cof}(\mathcal J_\kappa)
   =\max\{\operatorname{cof}(\mathcal J),c_\kappa\}
 \tag{1}
\]
holds for every proper productive \(\sigma\)-ideal \(\mathcal J\) on \(2^\omega\) containing every singleton, without the extra Weak Fubini Property.

**Answer.** The formula can fail already under CH: for \(\kappa=\omega_1\) the example below has \(\operatorname{cof}(\mathcal J_{\omega_1})=\aleph_1\) but \(\operatorname{cof}(\mathcal J)\ge\aleph_2\). This refutes its general assertion as a theorem of ZFC. We also give a corrected, exact ZFC formula using the least productive Weak Fubini enlargement of \(\mathcal J\).

## 1. Notation and the original construction

For an injection \(\varphi:\omega\to\kappa\) write
\[
 P_\varphi:2^\kappa\longrightarrow 2^\omega,\quad
 P_\varphi(x)=x\circ\varphi,\qquad
 B_\varphi=P_\varphi^{-1}[B]\quad (B\subseteq2^\omega).
\]
The image of a set \(D\subseteq2^\kappa\) under \(P_\varphi\) is denoted by \(P_\varphi[D]\). This is the author's \(\varphi^*D\) notation. For another injection \(\psi:\omega\to\lambda\), when \(\varphi:\omega\to\omega\) we have
\[
 (B_\varphi)_\psi=B_{\psi\circ\varphi}.
 \tag{2}
\]

By Fact 1.1 of the source, productivity of \(\mathcal J\) on \(2^\omega\) is equivalent to \(B\in\mathcal J\Rightarrow B_\varphi\in\mathcal J\) for every injection \(\varphi:\omega\to\omega\). The Weak Fubini Property (WFP) is the reverse implication for every such \(\varphi\). For productive \(\mathcal J\) the lifted ideal on \(2^\kappa\) is precisely
\[
 \mathcal J_\kappa=\{D\subseteq2^\kappa:\exists\varphi\in\operatorname{Inj}(\omega,\kappa)\
                      P_\varphi[D]\in\mathcal J\},
 \tag{3}
\]
as observed in the source. In this manuscript we consider uncountable \(\kappa\), matching the original question. The symbol \(c_\kappa\) denotes \(\operatorname{cof}([\kappa]^{\le\aleph_0},\subseteq)\), not the continuum.

For later use, if \(\operatorname{ran}\varphi\subseteq\operatorname{ran}\psi\) and \(\varphi\) witnesses \(D\in\mathcal J_\kappa\), then \(\psi\) is also a witness: set \(\eta=\psi^{-1}\circ\varphi\), and observe that \(P_\psi[D]\subseteq(P_\varphi[D])_\eta\in\mathcal J\). Consequently (3) is downward and countable-union closed, by collecting the countably many coordinate ranges of prospective witnesses into one countable range, and then applying the \(\sigma\)-ideal property of \(\mathcal J\). It contains all singleton points, and is proper whenever \(\mathcal J\) is proper: every coordinate projection of the full cube is the full \(2^\omega\), which does not belong to \(\mathcal J\).

## 2. The exact replacement formula, in ZFC

Fix \(e:\omega\to\omega\) with \(e(n)=2n\) and define
\[
 \widehat{\mathcal J}=\{B\subseteq2^\omega:B_e\in\mathcal J\}.
 \tag{4}
\]

**Theorem 1.** For an arbitrary proper productive \(\sigma\)-ideal \(\mathcal J\) containing all points:
1. \(\widehat{\mathcal J}\) is the least proper productive \(\sigma\)-ideal containing \(\mathcal J\) that has WFP.
2. For every uncountable \(\kappa\), \(\mathcal J_\kappa=\widehat{\mathcal J}_\kappa\).
3. For every such \(\kappa\),
\[
 \boxed{\operatorname{cof}(\mathcal J_\kappa)
       =\max\{\operatorname{cof}(\widehat{\mathcal J}),c_\kappa\}.}
 \tag{5}
\]

**Proof.** In (4) one may equivalently require existence of an arbitrary injection \(\varphi:\omega\to\omega\) with \(B_\varphi\in\mathcal J\). Indeed, if \(B_\varphi\in\mathcal J\), the injection from \(\operatorname{ran}\varphi\) to \(\operatorname{ran}e\) defined by \(\varphi(n)\mapsto e(n)\) extends to an injection \(\psi:\omega\to\omega\): the unassigned target set \(\omega\setminus\operatorname{ran}e\) is infinite and so can accommodate the at most countably many remaining domain points. Then \(B_e=(B_\varphi)_\psi\in\mathcal J\) by productivity. The converse is immediate.

Since inverse images respect subsets and countable unions, \(\widehat{\mathcal J}\) is a \(\sigma\)-ideal. It is proper, since \((2^\omega)_e=2^\omega\). It contains \(\mathcal J\) by productivity. To see productivity of \(\widehat{\mathcal J}\), suppose \(B_e\in\mathcal J\), and fix an injection \(\eta:\omega\to\omega\). The map \(e(n)\mapsto e(\eta(n))\) likewise extends to an injection \(\psi\) of all \(\omega\); the complement of \(\operatorname{ran}(e\circ\eta)\) is infinite. Thus
\[
 (B_\eta)_e=B_{e\circ\eta}=(B_e)_\psi\in\mathcal J,
\]
giving \(B_\eta\in\widehat{\mathcal J}\). If instead \(B_\eta\in\widehat{\mathcal J}\), then \(B_{e\circ\eta}\in\mathcal J\), so the equivalent existential description of (4) gives \(B\in\widehat{\mathcal J}\). This is WFP. Finally, if any productive ideal \(\mathcal K\supseteq\mathcal J\) has WFP, \(B\in\widehat{\mathcal J}\) implies \(B_e\in\mathcal K\), hence \(B\in\mathcal K\). Part 1 follows.

The inclusion \(\mathcal J_\kappa\subseteq\widehat{\mathcal J}_\kappa\) is immediate. Conversely, suppose \(\chi:\omega\to\kappa\) witnesses \(D\in\widehat{\mathcal J}_\kappa\). Set \(B=P_\chi[D]\), so \(B_e\in\mathcal J\). Because \(\kappa\) is uncountable, choose an injection \(\psi:\omega\to\kappa\) with \(\psi\circ e=\chi\) by assigning countably many distinct fresh coordinates to the odd integers. Then
\[
 P_\psi[D]\subseteq B_e\in\mathcal J.
\]
Thus \(D\in\mathcal J_\kappa\), proving part 2. Apply Kraszewski's Corollary 2.6, whose hypotheses now hold for \(\widehat{\mathcal J}\), to obtain (5). \(\square\)

In particular the lifted ideal loses the distinctions between a productive ideal and its WFP enlargement. More explicitly, for any fixed \(\chi:\omega\to\kappa\), where \(\kappa\) is uncountable, one can recover the enlargement from the lift:
\[
 B\in\widehat{\mathcal J}\iff B_\chi\in\mathcal J_\kappa.
 \tag{6}
\]
The forward direction follows by part 2, since \(P_\chi[B_\chi]=B\). For the reverse, use part 2 and enlarge a witness \(\psi\) for \(B_\chi\in\widehat{\mathcal J}_\kappa\) until \(\operatorname{ran}\psi\supseteq\operatorname{ran}\chi\). The projection \(P_\psi[B_\chi]\) is exactly \(B_{\psi^{-1}\circ\chi}\), because every real on \(\operatorname{ran}\psi\) satisfying the restriction can be extended freely to the full cube. WFP of \(\widehat{\mathcal J}\) gives \(B\in\widehat{\mathcal J}\). This also shows that two proper productive ideals have the same lift at one uncountable cardinal precisely when they have the same WFP enlargement, in which case their lifts agree at all uncountable cardinals.

## 3. A set of reals with sparse coordinate-projection coincidences under CH

Assume CH for the remainder of the construction. Enumerate all injections \(\omega\to\omega\) as \((\varphi_\xi:\xi<\omega_1)\). We construct distinct reals \(a_\alpha\in2^\omega\) for \(\alpha<\omega_1\) recursively. At stage \(\alpha\), choose \(a_\alpha\) avoiding the following coincidences, for all \(\xi,\beta<\alpha\):
\[
 \begin{split}
 &a_\alpha=a_\beta;\\
 &P_{\varphi_\xi}(a_\alpha)=a_\beta,\qquad
   a_\alpha=P_{\varphi_\xi}(a_\beta);\\
 &P_{\varphi_\xi}(a_\alpha)=P_{\varphi_\xi}(a_\beta).
 \end{split}
 \tag{7}
\]
Also avoid \(P_{\varphi_\xi}(a_\alpha)=a_\alpha\) for all \(\xi<\alpha\) such that \(\operatorname{ran}\varphi_\xi\) has infinite complement.

The forbidden sets in (7) are points or fibers of coordinate projections. Each projection fiber is closed nowhere dense, since an injection has infinitely many distinct coordinates and any basic open cylinder fixes only finitely many of them. The additional fixed-point sets are closed, being intersections of the closed equality conditions \(x(n)=x(\varphi_\xi(n))\).

For an injection with coinfinite range infinitely many \(n\) satisfy \(\varphi_\xi(n)\ne n\): if all sufficiently large \(n\) were fixed, the complement of its range would be finite. To prove its fixed-point set nowhere dense, start with any finite prescribed prefix. Choose some moved \(n\) beyond that prefix. If the bit at \(\varphi_\xi(n)\) is assigned, assign the opposite bit to \(n\); if not, assign them different bits. The resulting nonempty subcylinder misses the fixed-point set. Therefore all excluded sets at stage \(\alpha\) are nowhere dense, and there are only countably many of them. Baire category gives a choice of \(a_\alpha\). The first requirement includes all old reals (and at nonzero stages the displayed indices range over them). Thus the construction gives an injective enumeration \(A=\{a_\alpha:\alpha<\omega_1\}\).

We record three properties.

* For each injection \(\varphi=\varphi_\xi\), the set of \(a\in A\) with \(P_\varphi(a)\in A\setminus\{a\}\) is countable. Indeed an equality \(P_\varphi(a_\alpha)=a_\beta\) with \(\alpha\ne\beta\) and \(\max(\alpha,\beta)>\xi\) would have been forbidden at the larger of these two stages, by the second line of (7). Thus both endpoints of every exceptional pair have index at most \(\xi\).
* For each injection \(\varphi_\xi\) and each \(y\in2^\omega\), \(A\cap P_{\varphi_\xi}^{-1}[\{y\}]\) is countable. If two distinct reals \(a_\alpha,a_\beta\) have this common projection and \(\max(\alpha,\beta)>\xi\), the third line of (7) excludes the equality. So each fiber has at most the countably many points indexed \(\le\xi\) and at most one later point.
* For each injection \(\varphi\) with coinfinite range, \(A\cap P_\varphi^{-1}[A]\) is countable. The first property deals with projection to a distinct member of \(A\); the additional fixed-point exclusions handle projection to the same real, which can occur only at a stage \(\alpha\le\xi\).

## 4. Encode a large-cofinality ideal on \(A\)

Let \(\mathcal I\) be the nonstationary ideal on \(\omega_1\), transported to \(A\) by \(\alpha\mapsto a_\alpha\). Thus \(B\subseteq A\) belongs to \(\mathcal I\) precisely when \(\{\alpha:a_\alpha\in B\}\) is nonstationary. This is a proper \(\sigma\)-ideal, since a countable intersection of clubs in \(\omega_1\) is club. It contains all countable subsets of \(A\), which pull back to bounded subsets of \(\omega_1\).

For completeness, \(\operatorname{cof}(\mathcal I)>\omega_1\). If a family \((N_\xi:\xi<\omega_1)\) of nonstationary subsets of \(\omega_1\) is proposed as cofinal, select clubs \(C_\xi\) disjoint from \(N_\xi\). (Smaller nonempty families can be listed with repetitions.) Their diagonal intersection
\[
 D=\{\delta<\omega_1:\forall \xi<\delta\ \delta\in C_\xi\}
\]
is club. Enumerate \(D\) increasingly and continuously as \((d_\alpha:\alpha<\omega_1)\). The set \(S=\{d_{\alpha+1}:\alpha<\omega_1\}\) is unbounded, and nonstationary because it misses the club of entries of nonzero limit index. For each \(\xi\) choose \(\delta\in S\) with \(\delta>\xi\); then \(\delta\in D\cap C_\xi\), hence \(\delta\notin N_\xi\). Thus no \(N_\xi\) contains \(S\). Transporting by the bijection proves the claimed strict cofinality bound.

Define \(\mathcal J\) on \(2^\omega\) as the \(\sigma\)-ideal generated by the following three collections of cylinders:
\[
 \begin{array}{ll}
  B_\varphi & (B\in\mathcal I,\ \varphi:\omega\hookrightarrow\omega);\\
  \{y\}_\varphi & (y\in2^\omega,\ \varphi:\omega\hookrightarrow\omega);\\
  A_\varphi & (\varphi:\omega\hookrightarrow\omega,\ 
                      \omega\setminus\operatorname{ran}\varphi\text{ infinite}).
 \end{array}
 \tag{8}
\]
In (8) the braces \(\{y\}\) designate a singleton subset of the base Cantor space; its cylinder need not be a singleton. Identity-coordinate singleton cylinders ensure that the ideal contains every point.

Every generator has intersection with \(A\) in \(\mathcal I\). For the first kind, \(A\cap B_\varphi\) is contained in \(B\) together with the countably many possible distinct-point projection coincidences, by the first property of Section 3. For the second kind the fiber property applies; for the third kind the final, coinfinite-projection property applies. Closure of \(\mathcal I\) under subsets and countable unions then gives
\[
  \mathcal J\cap\mathcal P(A)\subseteq\mathcal I.
\]
Conversely each \(B\in\mathcal I\) is a generator of the first kind with \(\varphi=\mathrm{id}\). Therefore
\[
 \mathcal J\cap\mathcal P(A)=\mathcal I,\qquad A\notin\mathcal J.
 \tag{9}
\]
In particular \(\mathcal J\) is proper.

Productivity also holds. For any injection \(\psi:\omega\to\omega\), applying its cylinder operation to a generator of (8) gives the same kind of generator with \(\varphi\) replaced by \(\psi\circ\varphi\), by (2). In the third case coinfinite range is preserved: \(\psi[\omega\setminus\operatorname{ran}\varphi]\) is infinite and disjoint from \(\operatorname{ran}(\psi\circ\varphi)\). The cylinder operation respects unions and inclusions, so it takes every member of the generated \(\sigma\)-ideal into \(\mathcal J\). This is productivity in exactly the sense of the original paper.

If \(\mathcal B\) is cofinal in \(\mathcal J\), then \(\{B\cap A:B\in\mathcal B\}\) is cofinal in \(\mathcal I\), by (9): every \(I\in\mathcal I\) belongs to \(\mathcal J\) and is contained in \(A\). Consequently
\[
 \operatorname{cof}(\mathcal J)\ \ge\ \operatorname{cof}(\mathcal I)
 \ \ge\ \aleph_2.
 \tag{10}
\]

## 5. The lift has small cofinality

The WFP enlargement from (4) admits a particularly simple description here. Indeed, \(\widehat{\mathcal J}\) contains \(A\), because \(A_e\) is among the generators in (8). Thus after passing to the lift, every full \(A\)-cylinder is available even on coordinates with respect to which \(A\) itself was not small on the base.

We verify explicitly that \(\mathcal J_{\omega_1}\) is the \(\sigma\)-ideal generated by
\[
  A_\eta,\quad\{y\}_\eta
  \qquad(\eta:\omega\hookrightarrow\omega_1,\ y\in2^\omega).
 \tag{11}
\]
Every such \(A_\eta\) belongs to \(\mathcal J_{\omega_1}\) by (6), since \(A\in\widehat{\mathcal J}\). Equivalently, one may extend \(\operatorname{ran}\eta\) by an infinite disjoint set of coordinates and write \(\eta=\chi\circ e\) with \(\chi:\omega\to\omega_1\) injective; then \(P_\chi[A_\eta]=A_e\in\mathcal J\). The singleton cylinders belong to the lift directly from (3).

Conversely, take \(Z\in\mathcal J_{\omega_1}\), witnessed by \(\chi:\omega\to\omega_1\). Its projection \(P_\chi[Z]\) is covered by a countable collection of generators from (8). Pulling this cover back through \(P_\chi\) covers \(Z\) by corresponding cylinders at the coordinate injections \(\chi\circ\varphi\). The generators of the first kind are now contained in \(A_{\chi\circ\varphi}\); generators of the second and third kinds are members of (11). This proves (11).

By CH there are \(\aleph_1\) injections \(\omega\to\omega_1\), since \(\aleph_1^{\aleph_0}=(2^{\aleph_0})^{\aleph_0}=2^{\aleph_0}=\aleph_1\). Also there are \(\aleph_1\) choices of \(y\). Hence the collection of countable unions of sets from (11) has cardinality at most \(\aleph_1\) and is cofinal in \(\mathcal J_{\omega_1}\). We already proved from (3) that this lift is always a proper \(\sigma\)-ideal containing all singleton points if the base ideal has those properties. Such an ideal has no countable cofinal family: if \((D_n:n<\omega)\) were one, then \(\bigcup_nD_n\) would be an ideal member containing every singleton of the space, contradicting properness. Therefore
\[
 \boxed{\operatorname{cof}(\mathcal J_{\omega_1})=\aleph_1
           <\operatorname{cof}(\mathcal J).}
 \tag{12}
\]
Since \(c_{\omega_1}=\aleph_1\) (countable initial segments form a cofinal family of countable sets, and no countable family covers \(\omega_1\)), (12) contradicts (1).

The counterexample is visibly not WFP: \(A_e\in\mathcal J\) whereas \(A\notin\mathcal J\). The source's WFP result itself is not contradicted; (5) describes exactly what can replace it without WFP. Under GCH, (10) can be sharpened to \(\operatorname{cof}(\mathcal J)=\aleph_2\) by the trivial upper bound \(2^{|2^\omega|}=2^{\aleph_1}=\aleph_2\).

## 6. Scope and literature

The negative example is a relative-consistency counterexample under CH to the universal formula; it does not assert that the example exists with an arbitrary prescribed continuum. The corrected formula and WFP enlargement theorem are ZFC results for every productive proper \(\sigma\)-ideal and uncountable lift. The original problem imposes no requirement of a Borel base or translation invariance; the constructed ideal is not claimed to have either property.

Priority check: original source, its abstract in the published JSL version, public literature queries by title/DOI and by productivity/WFP/cofinality, the author's subsequent *Transitive cardinal coefficients of ideals on generalized Cantor spaces* ([manuscript](https://www.math.uni.wroc.pl/~kraszew/sources/papers/Trgen3.pdf#page=2), Lemma 1.1), and related later papers were consulted. The subsequent manuscript explicitly continues to use WFP, and no exact counterexample or corrected general formula was located. Both local WRS indexes, repository entries, and publicly indexed Hexagon/aiXiv matches were also checked with no exact prior solution found. This is a candidate paper proof, not proof of novelty or a claim of peer review. The specific numbered Corollary 2.6 of Kraszewski is used (and credited) in deriving (5).
