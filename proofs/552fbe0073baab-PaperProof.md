# Rapid measure-zero ultrafilters cannot exist after adding sufficiently many random reals

## Question and answer

Silvan Horvath and Tan Özalp, [*Laver ultrafilters*, arXiv:2602.01478v1 (2026)](https://arxiv.org/abs/2602.01478), Problem 3 (p. 24 of the PDF), ask whether Laver ultrafilters exist in the random model. Their convention, stated at the beginning of Section 4, is to add \(\lambda\geq\omega_2\) random reals to a ground model of CH.

**Theorem.** Let \(V\models\mathrm{ZFC}\) and let
\(\lambda>(2^{\aleph_0})^V\) be a cardinal. In the extension by the product measure algebra adding \(\lambda\) random reals there is no rapid measure-zero ultrafilter. Consequently there is no Laver ultrafilter in any of the random models in Problem 3. This gives a negative answer to the question.

Here a measure-zero ultrafilter means that for every
\(F:\omega\to2^\omega\) some \(A\in\mathcal U\) has
\(\mu(\overline{F[A]})=0\), where \(\mu\) is fair-coin product measure on \(2^\omega\). The closure requirement is important (only asking that the image itself have measure zero would be vacuous for a countable image). In fact the proof rules out a free filter that is both rapid and satisfies this selection property.

For completeness, the implication from Laver ultrafilters follows directly from the authors' Definition 2.1. Given finite partitions of \(\omega\) indexed by \(n\), a Laver ultrafilter contains a set meeting at most \(n+1\) members of the \(n\)-th partition. For an increasing \(h\in\omega^\omega\), apply this to the partition into singletons below \(h(n)\) and the tail. The resulting member \(B\) satisfies
\[
 |B\cap h(n)|\leq n+1\qquad(n<\omega).
 \tag{1}
\]
This is a usual rapidness bound, with harmless index shift. Given \(F:\omega\to2^\omega\), take the partitions by the first \(n\) binary digits of \(F\). The closure of the image of the resulting member of the ultrafilter lies in at most \(n+1\) cylinders of length \(n\), so its measure is at most \((n+1)2^{-n}\) for every \(n\). It is therefore null. These implications also follow from the paper's Proposition 3.2 and Corollary 3.8.

## 1. A probability lemma

On a probability space let \((R_i)_{i<\omega}\) be independent identically distributed fair-coin random elements of \(2^\omega\). Let \(A\) be a random subset of \(\omega\), meaning that each event \(i\in A\) is measurable. The rule producing \(A\) may depend on the entire random sample and on arbitrary additional random variables. Suppose that
\[
 \mu(\overline{\{R_i:i\in A\}})=0
 \quad\hbox{almost surely}.
 \tag{2}
\]
Write
\[
 p_i=\mathbb P(i\in A).
\]
Then
\[
 \lim_{i\to\infty}p_i=0.
 \tag{3}
\]

**Proof.** Suppose instead that there exist \(\varepsilon>0\)
and a fixed infinite set \(H=\{i_0<i_1<\cdots\}\) with
\(p_i\geq\varepsilon\) for every \(i\in H\). For every clopen
\(C\subseteq2^\omega\), the strong law of large numbers for the independent sample along \(H\) gives
\[
 \lim_{m\to\infty}\frac{1}{m}
 \left|\{k<m:R_{i_k}\in C\}\right|=\mu(C)
 \quad\hbox{almost surely}.
 \tag{4}
\]
There are only countably many clopen sets, so there is one event of probability one on which (4) holds for all of them simultaneously.

Fix any outcome in that event also satisfying (2).
The closed set in (2) is compact and null. For each real \(\eta>0\), it is contained in a clopen set \(C\) of measure less than \(\eta\): first cover by an open set of measure less than \(\eta\), then use a finite subcover by basic cylinders contained in the open set. This cover can depend on the outcome, because (4) already holds for every clopen \(C\) there. Therefore
\[
 \limsup_{m\to\infty}\frac{1}{m}|\{k<m:i_k\in A\}|
 \leq \mu(C)<\eta.
\]
As \(\eta\) is arbitrary, these averages tend to zero almost surely. They are bounded by one, so bounded convergence yields
\[
 0=\lim_{m\to\infty}\mathbb E\left[
       \frac{1}{m}|\{k<m:i_k\in A\}|\right]
   =\lim_{m\to\infty}\frac{1}{m}
      \sum_{k<m}p_{i_k}.
\]
The last expression is at least \(\varepsilon\) for each \(m\), a contradiction. This proves (3). \(\square\)

We emphasize that \(A\) need not be independent of any \(R_i\).
Only the marginal joint distribution of the sample itself is required to be the ordinary independent product distribution. The simultaneous law (4) is what handles the sample-dependent null closed set.

## 2. The support of all ground-model rapidness witnesses

Let \(\mathbb B_\lambda\) be the product random algebra on
\((2^\omega)^\lambda\), using the probability algebra of the product Baire sets modulo null sets, and let \(G\) be generic over \(V\). Every Boolean element has a representative depending on countably many random-real coordinates. The algebra is ccc, and every name for a subset of \(\omega\) can be read from a countable set of coordinates: take the union of countable supports of the Boolean values of its individual membership statements.

Suppose for a contradiction that a condition \(p\in\mathbb B_\lambda^+\) forces that \(\dot{\mathcal U}\) is a free rapid measure-zero ultrafilter. For each increasing \(h\in(\omega^\omega)^V\), choose in \(V\) one name \(\dot B_h\) such that \(p\) forces
\[
 \dot B_h\in\dot{\mathcal U},
 \qquad |\dot B_h\cap h(n)|\leq n+1\quad(n<\omega).
 \tag{5}
\]
This is possible by rapidness and the maximum principle; replace the chosen name by an ordinary subset-of-\(\omega\) name below \(p\) if needed (e.g. assign the empty set off \(p\)). Let \(J\subseteq\lambda\) be the union of a countable support of \(p\) and countable supports of all the names \(\dot B_h\).
Then
\[
 |J|^V\leq(2^{\aleph_0})^V<\lambda.
 \tag{6}
\]

Work in an extension with \(p\in G\), and put
\(W=V[G_J]\), where \(G_J\) is the restriction to the complete coordinate subalgebra \(\mathbb B_J\). All the sets \(B_h=\dot B_h^G\) belong to \(W\). The bounds in (5) are absolute, and each \(B_h\) is a member of the proposed ultrafilter in the full extension. We do not require \(\mathcal U\) to belong to \(W\).

We use two standard properties of product measure forcing.

* **Coordinate factorization.** For disjoint coordinate sets, one may first force with the product measure algebra on the first set and then with the random algebra on the other set as computed in the first extension. This is factorization via product probability, not the finite-support poset product of two random forcings. The usual Fubini isomorphism identifies the first complete subalgebra with the given coordinate subalgebra and interprets the quotient by the remaining product measure. In particular, the untouched coordinates are independent random samples over \(W\).
* **Bounding.** Random forcing on any number of coordinates is \(\omega^\omega\)-bounding. Indeed if \(\dot f\) is a name for a member of \(\omega^\omega\), below a condition forcing this choose \(h(n)\) such that the measure (relative to that condition) of \(\dot f(n)>h(n)\) is at most \(2^{-n}\). The first Borel--Cantelli lemma implies that \(\dot f\leq^*h\) is forced below the condition. We can replace \(h\) by a strictly increasing pointwise larger ground function.

The factorization is, for example, precisely the natural product-coordinate isomorphism in D. H. Fremlin, [*Measure Theory*, vol. 5, Sections 551Q and 552P](https://www1.essex.ac.uk/maths/people/fremlin/chap55.pdf#page=40); the proof uses the equivalence between product nullity and the nullity of almost every section. The countable support observation also follows directly from the product Baire sigma-algebra, generated by finite-coordinate cylinders. The strategy of reserving the ground rapidness names on at most continuum many coordinates is already useful in the classical exclusion of rapid P-points by many random reals (see Fremlin, Section 553H); the argument below replaces the P-point step with the probability lemma.

## 3. A fresh random sample and a thin intersection

By (6), choose in \(V\) distinct coordinates
\(\xi_i\in\lambda\setminus J\) for \(i<\omega\). Let
\(R_i\) denote the random real on coordinate \(\xi_i\).
Over \(W\) this is the independent fair-coin sample used in Section 1.

Because \(p\) forces the measure-zero property, choose a name \(\dot A\) with \(p\) forcing
\[
 \dot A\in\dot{\mathcal U},
 \qquad
 \mu(\overline{\{R_i:i\in\dot A\}})=0.
 \tag{7}
\]
Factor the forcing through \(W\). The condition \(p\) is on the first coordinates and belongs to their generic filter. In the remaining forcing, the name for \(A=\dot A^G\) therefore satisfies the null-closure assertion. By countable support, after factoring choose a countable set \(K\) of remaining coordinates containing all the \(\xi_i\) and supporting this name, and take the product probability measure on \((2^\omega)^K\) in \(W\).

In this probability space the coordinate projections \(R_i\) are independent fair-coin random elements of \(2^\omega\). The Boolean membership values for the name \(A\) can be represented by measurable (Borel) sets of this space. By their simultaneous countably many representatives they define a random subset of \(\omega\) in \(W\). The assertion in (7) about the closure is a Borel event involving these representatives and the samples: for every level \(n\), take the finite set of prefixes \(R_i\restriction n\) with \(i\in A\), and test that its cardinality divided by \(2^n\) tends to zero. It is absolute between the countable-coordinate extension and further extensions. Since it is forced by the residual forcing with \(p\) already satisfied, the event has probability one. Thus we may apply Section 1 inside \(W\). With
\[
 p_i=\mathbb P_W(i\in A)
\]
computed in \(W\) over \(K\), we have \(p_i\to0\).

Choose in \(W\) a strictly increasing \(f\in\omega^\omega\) satisfying
\[
 i\geq f(n)\quad\Longrightarrow\quad p_i\leq2^{-n}.
 \tag{8}
\]
The initial coordinate forcing from \(V\) to \(W\) is random forcing, hence bounding. Consequently some strictly increasing \(h\in(\omega^\omega)^V\) eventually dominates \(f\).
The name \(\dot B_h\) is among the previously fixed ground witnesses, so \(B_h\in W\), and for all sufficiently large \(n\), (5) gives
\[
 |B_h\cap f(n)|\leq |B_h\cap h(n)|\leq n+1.
 \tag{9}
\]
In particular the following numerical sum, computed entirely in \(W\), is finite. For a sufficiently large \(n_0\), partition the natural numbers above \(f(n_0)\) into the intervals \([f(n),f(n+1))\), \(n\geq n_0\). By (8)--(9),
\[
 \begin{split}
 \sum_{i\in B_h}p_i
 &\leq f(n_0) +
      \sum_{n\geq n_0}
          |B_h\cap[f(n),f(n+1))|\,2^{-n}\\
 &\leq f(n_0)+\sum_{n\geq n_0}(n+2)2^{-n}<\infty .
 \end{split}
 \tag{10}
\]
Notice that \(B_h\) is fixed when computing the probabilities on the remaining coordinates; it is not a random set in that probability space.

By the first Borel--Cantelli lemma, in the residual extension by the coordinates in \(K\), the set of \(i\in B_h\) that belong to \(A\) is finite almost surely. Equivalently, the residual random forcing forces that \(A\cap B_h\) is finite; no independence of the membership events for \(A\) is used. The same intersection is finite in the full extension. But \(A,B_h\in\mathcal U\) by (5) and (7), contradicting the finite-intersection property of a free ultrafilter. This proves the theorem. \(\square\)

## 4. Scope and literature check

For the random model of Problem 3, the ground model satisfies CH and \(\lambda\geq\omega_2\), so (6) holds for every such \(\lambda\), including singular ones. The proof does not use a P-point, the preservation of a P-point, or a delta-system thinning; it actually excludes any rapid free filter having the closed-null image selection property.

For comparison, the zero-measure assertion concerns closures of images of maps \(\omega\to2^\omega\), not measurability of an ultrafilter regarded as a subset of the Cantor space. The absence of rapid P-points in the random model is classical and is not claimed as new here. The authors explicitly distinguished the unsettled existence question in Problem 3 from failure of generic existence (their Corollary 4.14). The argument above proves absence of the individual ultrafilters, not just non-generic existence.

The original preprint was verified as version 1, dated February 1, 2026. Searches of the authors' public follow-up material, publicly indexed preprint platforms, and both locally available WRS question-answer/paper indexes did not locate the same proof or an affirmative answer to Problem 3. This is a candidate paper proof, not a claim of human peer review. Problems 1 and 2 of the article are not addressed here.
