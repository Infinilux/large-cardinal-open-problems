# The summable-ideal remainder: the specified map is not open, and open-surjection existence is independent

## Problem

This is the second concrete space in the comments to Hart–van Mill, *Problems on βN*, Topology and its Applications **364** (2025), 109092, [final paper, pp. 6–7, Questions 17–18](https://pure.tudelft.nl/ws/portalfiles/portal/240511565/1-s2.0-S0166864124002773-main.pdf#page=8), [DOI 10.1016/j.topol.2024.109092](https://doi.org/10.1016/j.topol.2024.109092), [arXiv:2205.11204](https://arxiv.org/abs/2205.11204). The density-zero case of the comments is separately answered in [the companion note](../PaperProof.md).

Let \(\mathbb N=\{1,2,\ldots\}\), \(w(A)=\sum_{n\in A}1/n\), and

\[
\mathcal I_\Sigma=\{A:w(A)<\infty\},\qquad
F_\Sigma=\{u\in\mathbb N^*:u\cap\mathcal I_\Sigma=\varnothing\}.
\]

**Theorem.**
1. In ZFC, no map induced by a function on the integers is an open continuous surjection from \(F_\Sigma\) onto \(\mathbb N^*\). In particular the factorial-interval map described by Hart and van Mill is not open on \(F_\Sigma\).
2. CH implies that \(F_\Sigma\) and \(\mathbb N^*\) are homeomorphic, so there is an open continuous surjection.
3. Todorčević's Open Coloring Axiom \(\mathrm{OCA}_T\) together with Martin's Axiom implies that there is no open continuous surjection from \(F_\Sigma\) onto \(\mathbb N^*\).

Thus existence in this second concrete case is independent of ZFC, relative to its consistency. The first part is elementary; the second and third parts use established classification and lifting theorems, respectively. We do not claim a new forcing-axiom consistency theorem.

## 1. No map induced by a discrete function can work

For \(A\subseteq\mathbb N\) use \(X_A=A^*\cap F_\Sigma\). As in the companion note, \(X_A=\varnothing\) iff \(A\in\mathcal I_\Sigma\), and these are exactly the clopen subsets of \(F_\Sigma\).

Suppose \(f:\mathbb N\to\mathbb N\) induces a surjection \(g=\beta f\restriction F_\Sigma\) onto \(\mathbb N^*\). By definition, \(B\in\beta f(u)\) iff \(f^{-1}(B)\in u\). Set

\[
s_k=w(f^{-1}(\{k\})).
\]

First \(s_k<\infty\) for every \(k\). Otherwise \(X_{f^{-1}(\{k\})}\ne\varnothing\), and a point in this set would map to the principal ultrafilter at \(k\), not to \(\mathbb N^*\). Conversely, for every infinite \(B\subseteq\mathbb N\), \(w(f^{-1}(B))=\sum_{k\in B}s_k=\infty\). Indeed, choose a free ultrafilter containing \(B\), then a preimage under the onto map \(g\). The preimage ultrafilter avoids \(\mathcal I_\Sigma\).

It follows that there are \(\epsilon>0\) and a finite set of exceptional labels such that \(s_k\ge\epsilon\) for every other \(k\). If not, recursively choose distinct \(k_j\) with \(s_{k_j}<2^{-j}\); their infinite set would have inverse-image mass at most 1, contrary to the preceding paragraph.

For every sufficiently large integer \(j\), with \(1/j<\epsilon\), choose a distinct \(k_j\) outside the finitely many exceptional labels and outside \(f[[1,2^j]]\). This is possible because only finitely many labels have been excluded at each step. The fiber at \(k_j\) has total mass at least \(\epsilon\), and every summand in it is at most \(2^{-j}\). By taking a finite initial part of its increasing enumeration until the mass first reaches \(1/j\), obtain a finite \(A_j\subseteq f^{-1}(\{k_j\})\) with

\[
\frac1j\le w(A_j)\le\frac1j+2^{-j}.
\tag{1}
\]

Put \(A=\bigcup_j A_j\). The fibers are disjoint, so (1) yields \(w(A)=\infty\) and \(X_A\ne\varnothing\).

We show that \(g[X_A]\) has empty interior. Given any infinite \(C\subseteq\mathbb N\), we can find an infinite \(B\subseteq C\) with

\[
w(A\cap f^{-1}(B))<\infty.
\tag{2}
\]

If \(C\) contains infinitely many labels outside \(\{k_j:j\text{ was used}\}\), choose \(B\) there; the mass is zero. Otherwise infinitely many \(k_j\) belong to \(C\). Choose a subsequence \(k_{j_i}\) in \(C\) with \(j_i\ge2^i\), and let it be \(B\). The mass in (2) is \(\sum_i w(A_{j_i})\), which is finite by (1). Because \(g^{-1}(B^*)=X_{f^{-1}(B)}\), (2) implies

\[
g[X_A]\cap B^*=\varnothing .
\]

Every nonempty open subset of \(\mathbb N^*\) contains \(C^*\) for some infinite \(C\); our infinite \(B\subseteq C\) has \(\varnothing\ne B^*\subseteq C^*\). It follows that \(g[X_A]\) has empty interior. This nonempty compact image of a clopen subset cannot be open, proving 1.

For the authors' factorial map, every fiber is finite, and for each interval \(k!<n\le(k+1)!\) its mass is at least \(k/(k+1)\): every term there is at least \(1/(k+1)!\). The inverse image of an infinite set of labels thus has infinite mass. A free ultrafilter on the labels pulls back to a family with positive finite intersections, which together with the dual filter of \(\mathcal I_\Sigma\) extends to an ultrafilter avoiding the ideal. This verifies surjectivity of the factorial map's extension. Part 1 gives nonopenness.

## 2. The positive answer under CH

The algebra of clopen subsets of \(F_\Sigma\) is \(\mathcal P(\mathbb N)/\mathcal I_\Sigma\); that of \(\mathbb N^*\) is \(\mathcal P(\mathbb N)/\mathrm{Fin}\). The argument is the same compactness and ultrafilter argument in Section 1 of the companion note.

The summable ideal is a proper \(F_\sigma\) ideal containing Fin: for each integer \(m\) the set of \(A\) with \(w(A)\le m\) is closed in the Cantor space (violation already occurs in a finite partial sum), and the ideal is the union of these closed sets. It is proper because the harmonic series diverges. Fin is also a proper \(F_\sigma\) ideal. By W. Just and A. Krawczyk, *On certain Boolean algebras P(ω)/I*, Trans. Amer. Math. Soc. **285** (1984), 411–429, [DOI 10.1090/S0002-9947-1984-0748847-1](https://doi.org/10.1090/S0002-9947-1984-0748847-1), Theorem 1 on p. 412, CH implies that the quotients over any two such proper \(F_\sigma\) ideals are isomorphic. Applying their theorem and Stone duality gives a homeomorphism of the two spaces. This proves 2 and explicitly attributes the positive direction to a classical theorem.

## 3. The negative answer under OCA_T + MA

We use two precise established lifting theorems, not a claim that every continuous map in ZFC is induced by a discrete one.

* The OCA Lifting Theorem for analytic P-ideals (I. Farah, *Analytic quotients*, Mem. Amer. Math. Soc. **148** (2000), no. 702, [DOI 10.1090/memo/0702](https://doi.org/10.1090/memo/0702), Theorem 3.3.5) is stated for arbitrary homomorphisms \(\Phi:\mathcal P(\mathbb N)\to\mathcal P(\mathbb N)/\mathcal J\) when \(\mathcal J\supseteq\mathrm{Fin}\) is analytic P or countably generated, assuming \(\mathrm{OCA}_T+\mathrm{MA}\). It decomposes the map into a Borel-liftable summand and a summand with nonmeager kernel. See I. Farah, S. Ghasemi, A. Vaccaro and A. Vignati, *Corona Rigidity*, [arXiv:2201.11618, Theorem 7.8, p. 56](https://arxiv.org/pdf/2201.11618#page=56), for the exact modern statement. More explicitly, there is \(b\in\mathcal P(\mathbb N)/\mathcal J\) such that \(a\mapsto\Phi(a)\wedge b\) has a Borel lifting and the kernel \(\{a:\Phi(a)\wedge\neg b=0\}\) is nonmeager in the Cantor space \(\mathcal P(\mathbb N)\). The summands are regarded as maps into their respective relative Boolean algebras.
* The Radon–Nikodym lifting theorem for a nonpathological analytic P-ideal upgrades a Borel-measurable lifting of such a Boolean homomorphism to a completely additive lifting. See Farah (2000), Theorem 1.9.1, and [*Corona Rigidity*, Definition 5.12 and Theorem 5.13(1), p. 28](https://arxiv.org/pdf/2201.11618#page=28). For precision about the form of the conclusion, M. Hrušák, [*Combinatorics of filters and ideals*, Definition 8.3 and Theorem 8.4, pp. 33–34 of the PDF](https://www.matmor.unam.mx/~michael/reprints_files/filters.pdf#page=33), explicitly states the RN property in the completely additive (inverse-image) form for homomorphisms from P(ω)/Fin, and attributes it to Farah for every nonpathological analytic P-ideal. The Baire-measurable-to-continuous step is [Farah (2000), Lemma 1.3.2], expressly recalled by A. Dow and I. Farah, [*Is P(ω) a subalgebra?*, proof of Lemma 3.1, p. 97](https://www.impan.pl/shop/publication/transaction/download/product/88953#page=7). The original monograph [author abstract](https://www.researchgate.net/publication/44551975_Analytic_quotients_theory_of_liftings_for_quotients_over_analytic_ideals_on_the_integers) likewise explicitly describes replacement of Baire-measurable liftings of homomorphisms by completely additive ones for those ideals. These precise statements are important: a possibly discontinuous Boolean-homomorphic lift alone would not suffice here. The full text of the 2000 monograph was not accessible for this check, but the theorem number, contents and form used above are independently supplied by the cited sources. The type of lifting needed here is an inverse-image map of a partial function on the integers. This concerns homomorphisms, not only isomorphisms. A completely additive lifting of a unital quotient map has domain all of N modulo the target ideal. Equivalently, a continuous Boolean-homomorphic lifting has this form, since each coordinate gives a clopen ultrafilter in the Cantor cube of subsets, hence a principal one.

The hypotheses on the target ideal in both theorems hold here. In addition to its \(F_\sigma\) definition, \(\mathcal I_\Sigma\) is a P-ideal: given \(A_i\in\mathcal I_\Sigma\), choose a finite cutoff \(n_i\) so \(w(A_i\setminus[1,n_i])<2^{-i-1}\); the union of these tails has finite mass and contains each \(A_i\) modulo finite. It is also the exhaustion ideal of the lower semicontinuous measure \(w\) itself, since a set has finite mass iff its tail masses tend to zero; a measure is a nonpathological submeasure.

Suppose \(g:F_\Sigma\to\mathbb N^*\) is a continuous open surjection, and let

\[
h:\mathcal P(\mathbb N)/\mathrm{Fin}\to
\mathcal P(\mathbb N)/\mathcal I_\Sigma
\]

be its unital Boolean pullback. Compose with the quotient map on the source to define

\[
\Phi(A)=h([A]_{\mathrm{Fin}}).
\]

Apply the OCA Lifting Theorem to this \(\Phi\). We claim the nonmeager-kernel summand is actually zero. If \(\neg b\ne0\), choose a representative \(D\) of \(\neg b\). Its corresponding clopen \(X_D\) is nonempty, so, by openness and compactness, \(g[X_D]=C^*\) for some **infinite** \(C\subseteq\mathbb N\). For every \(A\subseteq\mathbb N\),

\[
\begin{aligned}
\Phi(A)\wedge\neg b=0
&\Longleftrightarrow g^{-1}(A^*)\cap X_D=\varnothing\\
&\Longleftrightarrow A^*\cap C^*=\varnothing\\
&\Longleftrightarrow |A\cap C|<\infty.
\end{aligned}
\]

The sets on the last line form a meager subset of \(2^{\mathbb N}\) when \(C\) is infinite: they are the union, over \(n\), of the closed nowhere dense sets of \(A\) omitting \(C\setminus[1,n]\). This contradicts the kernel property of the decomposition. Thus \(\neg b=0\) and all of \(\Phi\) is Borel-liftable.

The Radon–Nikodym lifting theorem now gives a completely additive lifting \(A\mapsto f^{-1}(A)\) for a partial function \(f:D'\to\mathbb N\) with \(\mathbb N\setminus D'\in\mathcal I_\Sigma\) (from unitality of \(\Phi\)). Extend \(f\) arbitrarily to all integers. The extension changes all lifted sets only inside \(\mathbb N\setminus D'\), which is in the ideal. Thus for every \(A\subseteq\mathbb N\),

\[
h([A]_{\mathrm{Fin}})=[f^{-1}(A)]_{\mathcal I_\Sigma}.
\]

The clopen membership description therefore yields \(g=\beta f\restriction F_\Sigma\). For every \(u\in F_\Sigma\) and every \(A\subseteq\mathbb N\), membership of \(A\) in \(g(u)\) is precisely membership of \(f^{-1}(A)\) in \(u\). In this verification the target clopens \(A^*\) concern free ultrafilters; taking finite \(A\) confirms \(f^{-1}(A)\in\mathcal I_\Sigma\), so \(\beta f(u)\) is free as required. We have reduced the assumed map to one of the maps excluded by part 1, a contradiction. This proves 3.

The axioms \(\mathrm{OCA}_T+\mathrm{MA}\) are relatively consistent with ZFC by Todorčević's consistency proof (*Partition Problems in Topology*, Contemporary Mathematics 84 (1989), Chapter 8; see also P. McKenney, [arXiv:1303.5037, p. 5](https://arxiv.org/pdf/1303.5037#page=5), stating their joint consistency without extra large-cardinal strength). Together with the relative consistency of CH this establishes the stated independence. \(\square\)

## Scope and provenance

This resolves the summable-ideal special case of Question 18, and rules out the specific proposed map in ZFC. It combines the classical Just–Krawczyk and Farah theorems with the elementary obstruction of Section 1 and the clopen-kernel argument in Section 3. These ingredients have been attributed rather than claimed as new lifting or forcing results. The density-zero case is fully negative in ZFC, by a distinct argument in the companion note. Neither manuscript claims a classification of all compact zero-dimensional F-spaces.

The exact problem was checked in the final published paper. Searches by its DOI/arXiv identifier, authors, problem number, sum-ideal remainder and open map, together with available WRS paper and answer indices and the publicly searchable Hexagon and aiXiv records, did not locate a prior answer of the precise form above. This is not an exhaustive priority claim; the classical hypotheses and proof ingredients are expressly cited. The paper proof is for independent mathematical review.
