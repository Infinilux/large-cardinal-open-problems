# A nonergodic probability ideal has a definable selector but no shift-density property

**Candidate paper proof, in ZFC.** This answers negatively Question 8.1 of S. Müller, P. Schlicht, D. Schrittesser and T. Weinert, *Lebesgue's density theorem and definable selectors for ideals*, Israel Journal of Mathematics **249** (2022), 501–551, [DOI 10.1007/s11856-022-2312-8](https://doi.org/10.1007/s11856-022-2312-8), in the formulation of their [arXiv:1811.06489v5, §8, p. 27](https://arxiv.org/pdf/1811.06489v5#page=27). The source asks whether its shift-density property, existence of a simply definable selector, and ccc are equivalent for all simply definable sigma-ideals. The author publication page links precisely to this author version. The example below is a concrete, atomless probability null ideal and a Borel tree forcing inducing it. It has both ccc and a simply definable selector of the kind explicitly discussed in the source, but fails the source's shift-density property for every fixed choice of large sets in Definition 2.3.

This is not a failure of the usual measure-theoretic density theorem. The specific requirement which fails is the use of a single fixed family of tests on every translated tail.

## 1. A general obstruction for shift-invariant ideals

Write \(X=2^\omega\), let \(N_s=\{x:s\subseteq x\}\) for \(s\in2^{<\omega}\), and let \(\sigma_s:X\to N_s\) be prefixing by \(s\).

Let \(I\) be a proper sigma-ideal on \(X\) closed under images and preimages by every \(\sigma_s\). As in Definitions 2.1–2.3 and Remark 2.4 of the source, fix a family \(\mathcal L_I\) of large test sets, and put
\[
 D_I(A)=\{x:(\exists m)(\forall n\ge m)(\forall B\in\mathcal L_I)\
                 A\cap\sigma_{x\upharpoonright n}(B)\notin I\}.
\]
The shift-density property requires \(D_I(A)\triangle A\in I\) for every Borel \(A\).

**Lemma.** Suppose \(A\) is Borel, with \(\sigma_s^{-1}(A)=A\) for every finite \(s\). If \(A\notin I\) and \(X\setminus A\notin I\), then the shift-density property fails, independently of the choice of the fixed family \(\mathcal L_I\).

**Proof.** For any \(s\) and \(B\), the equality \(\sigma_s^{-1}(A)=A\) gives
\[
 A\cap\sigma_s(B)=\sigma_s(A\cap B).
\]
For every set \(C\subseteq X\), shift invariance gives \(\sigma_s(C)\in I\) iff \(C\in I\). Consequently the test in the definition of \(D_I(A)\) is equivalent to \(A\cap B\notin I\), independent of \(s\), \(x\), and \(n\). If all tests pass then \(D_I(A)=X\); otherwise \(D_I(A)=\varnothing\). Neither choice agrees with \(A\) modulo \(I\). \(\square\)

Thus a necessary condition for this particular density property is a zero-one law for Borel sets invariant under prefixing and deleting finite prefixes. Mere ccc of the sigma-ideal does not imply this law.

## 2. The probability ideal

For \(r\in(0,1)\), let \(\nu_r\) be the Bernoulli product probability on \(X\) with coordinate probabilities \(\nu_r(x_i=1)=r\), independently over \(i\). Fix the rational parameters \(p=1/3\) and \(q=2/3\), and define
\[
 \mu=\tfrac12\nu_p+\tfrac12\nu_q,\qquad
 I=\{C\subseteq X:\mu^*(C)=0\}.
\]
Equivalently, \(I\) consists of sets contained in a Borel \(\mu\)-null set. The Borel probability is atomless, and every nonempty ordinary cylinder has positive measure. It is even given by computable rational cylinder weights.

For any Borel \(C\) and finite sequence \(s\), Bernoulli independence gives
\[
 \nu_r(\sigma_s(C))=\nu_r(N_s)\nu_r(C)
\]
for \(r=p,q\), with \(\nu_r(N_s)>0\). The equality follows first on cylinders, then on Borel sets by the uniqueness theorem for finite measures. It implies preservation of nullity under prefixing for arbitrary sets by using Borel null covers and the continuous bijection between \(X\) and \(N_s\). More explicitly, if \(\sigma_s(C)\) is null, pulling back a Borel null cover intersected with \(N_s\) shows that both \(\nu_r^*(C)=0\); hence \(\mu^*(C)=0\). Likewise, if \(C\) is null then \(\sigma_s(C)\) is null. The same argument shows that \(\sigma_s^{-1}(D)\) is null whenever \(D\) is null. Thus \(I\) is shift invariant in the source's sense.

The Borel quotient by \(I\) is ccc: if \(B_i\) are positive Borel sets with pairwise null intersections, then for each positive integer \(k\), at most \(k\) of them have measure at least \(1/k\). This follows from finite additivity, since finite unions of the family have measure equal to the sum of the measures. Every member belongs to one of these countably many finite classes. The ideal is therefore ccc.

For the selector condition, the source itself explicitly notes on pp. 1–2 that its definable Borel-valued selector on the Lebesgue Borel codes transfers under the probability-space isomorphism theorem (Kechris, *Classical Descriptive Set Theory*, Theorem 17.41) to the null ideal of any Borel probability on a standard Borel space. Our probability is atomless, so one may fix a measure-preserving Borel isomorphism with coin-tossing measure, or use a conull Borel isomorphism and discard the fixed null complements. A fixed Borel isomorphism and its inverse induce the usual recursive transformations on Borel codes for preimages. They carry equality modulo the corresponding null ideals to equality modulo each other. Transporting the source's selector in this way gives the required Borel-valued selector, with the simple definability and universally Baire measurability on the valid Borel codes established there (allowing the fixed Borel isomorphism code as a real parameter).

There is also a direct description of one such selector on sets: assign to \(B\) the set
\[
 \{x:\lim_{n\to\infty}\mu(B\cap N_{x\upharpoonright n})/
                      \mu(N_{x\upharpoonright n})=1\}.
\]
The ratios are defined since every cylinder has positive measure. This output is Borel, is exactly invariant under changes to \(B\) on a \(\mu\)-null set, and agrees with \(B\) modulo \(I\) by the ordinary martingale convergence/differentiation theorem for the increasing finite cylinder partitions generating the Borel sigma-algebra. The general Borel-code definability assertion needed here is already an explicitly cited fact of the source, not an additional conjecture.

## 3. A tree-forcing presentation, including arbitrary null sets

To place the example directly within the source's §4.1, let \(P\) consist of the perfect trees \(T\subseteq2^{<\omega}\) such that
\[
 \mu([T]\cap N_s)>0\quad\text{for every }s\in T .
\]
Use inclusion as the extension order. The full tree belongs to \(P\). Every node restriction \(T_s=\{t\in T:t\subseteq s\text{ or }s\subseteq t\}\) of a tree in \(P\) belongs to \(P\): for nodes above \(s\) the slice is unchanged, and for nodes below \(s\) it has the positive measure of the slice at \(s\). Prefixing and unprefixing node cones also preserve positive slices, by the component formulas in §2.

This tree forcing is Borel in the standard tree code space: for each finite \(s\), \(\mu([T]\cap N_s)\) is the limit of the decreasing finite-level cylinder sums. Each such sum is a Borel (indeed finite-coordinate) function of the tree, and its positivity in the limit is a Borel condition. Being a perfect tree and having all required slices positive are countably many Borel conditions. Inclusion of tree codes is closed.

Every positive Borel set \(C\) contains the branch space of a condition of \(P\). First take a positive compact \(K\subseteq C\) by inner regularity of the Borel probability. Let \(K'\subseteq K\) be the closed support of \(\mu\) restricted to \(K\), obtained by removing the union of all cylinders having zero \(\mu\)-measure inside \(K\). Then \(K'\) has the same positive measure as \(K\). Every cylinder meeting \(K'\) has positive measure inside \(K'\). The tree of its finite prefixes has no isolated branches because \(\mu\) has no atoms, and has precisely the required positive slices. This gives a condition with branch space contained in \(C\).

Two conditions having a positive-measure intersection of branch spaces have a common extension by this observation. Conversely, a common extension has positive measure. Hence the same countable-chain-condition argument applies to \(P\).

Use the source's Definition 4.2, namely \(N_P\) is the family of those sets \(C\) which every condition can refine to a branch space disjoint from \(C\), and \(I_P\) is the sigma-ideal generated by \(N_P\). In fact,
\[
 N_P=I_P=I
\]
on **all** subsets of \(X\), not only the Borel sets.

* If \(C\in I\), let \(H\supseteq C\) be a Borel null cover. Given \(T\in P\), the Borel set \([T]\setminus H\) is positive, so the construction just given yields a condition refining \(T\) and disjoint from \(C\).
* If \(\mu^*(C)>0\), choose a Borel envelope \(H\supseteq C\) with \(\mu(H)=\mu^*(C)\). Such an envelope is obtained as a countable intersection of Borel covers with measure decreasing to the outer measure. Every positive Borel subset \(D\subseteq H\) intersects \(C\), for otherwise \(H\setminus D\) would be a Borel cover of \(C\) of strictly smaller measure. Choose \(T\in P\) with \([T]\subseteq H\). Every \(S\le T\) has positive Borel branch space inside \(H\), hence intersects \(C\). This shows \(C\notin N_P\).

Since \(I\) is already a sigma-ideal, the equality follows. In particular this is a simply definable shift-invariant tree ideal in exactly the source setting, not just an unrelated Borel probability algebra.

## 4. The counterexample to shift density

Let
\[
 A=\left\{x\in X:\lim_{n\to\infty}\frac1n\sum_{i<n}x_i=p\right\}.
\]
This is Borel by the countable quantifier description of convergence of the finite averages to the fixed rational \(p\). Adding or deleting finitely many coordinates does not change the limit or whether it exists, so \(\sigma_s^{-1}(A)=A\) for every finite \(s\).

By the strong law of large numbers for Bernoulli product measures,
\[
 \nu_p(A)=1,\qquad \nu_q(A)=0,\qquad \mu(A)=\tfrac12.
\]
Consequently neither \(A\) nor its complement belongs to \(I\). Apply the lemma in §1. For every fixed test family \(\mathcal L_I\), \(D_I(A)\) is empty or all of \(X\), and in either case
\[
 \mu\bigl(D_I(A)\triangle A\bigr)=\tfrac12>0 .
\]
In particular, the shift-density property of Definition 2.3 fails. This includes the source's chosen stem-empty test trees in Convention 2.2. It also applies if one instead tries replacing that convention by any fixed measure threshold or other fixed family of large tests. It does not apply to a different definition in which the normalized test family itself is allowed to depend on the current prefix.

This completes the negative answer to the three-way equivalence in Question 8.1. Both ccc and the existence of a simply definable selector hold, yet the shift-density property fails.

## 5. The adjacent Polish-metric question

The source also asks in the paragraph after Question 8.2 about a possible relationship between shift density and a natural Polish metric on Borel sets modulo the ideal. The same counterexample shows that the latter property does **not** imply the former in general.

Indeed the probability algebra has the natural metric \(d([B],[C])=\mu(B\triangle C)\). It is separable because finite unions of ordinary cylinders are dense in measure by regularity of the Borel probability. It is complete: from a Cauchy sequence first take a subsequence with successive symmetric differences of summable measure. By the Borel–Cantelli lemma the membership indicators of this subsequence are eventually constant almost everywhere, and their eventual value defines a Borel limiting set modulo a null set; the subsequence, and hence the original Cauchy sequence, converges to it in \(d\). Thus the quotient is Polish even though §4 proves no shift-density property for any fixed family of large sets.

## Sources, scope and priority

* Original numbered question: [Müller–Schlicht–Schrittesser–Weinert, arXiv:1811.06489v5, p. 27, Q8.1](https://arxiv.org/pdf/1811.06489v5#page=27). Definitions 2.1–2.3 and Remark 2.4, pp. 5–6, give exactly the fixed-family tail test. The source's probability-selector fact is on pp. 1–2 and its tree definitions on pp. 7–8.
* The [author publication page](https://dmg.tuwien.ac.at/sandramueller/publication/published/2022/05/02/PaperLebesgueDensity.html) records the 2022 Israel J. Math. paper and links the above arXiv text. The publisher's full final text was not independently accessible. Thus the numbering stated here is that of the linked author version.
* The probability-space isomorphism theorem, density/martingale theorem, Bernoulli strong law, elementary measure algebra facts, and original paper's selector framework are established results. The paper proof here is their direct application with a nonergodic rational Bernoulli mixture and the fixed-family obstruction.
* The full public web searches for the exact title/ID, question, shift-density plus nonergodic/Bernoulli/tail obstruction, author publication updates, indexed Hexagon, aiXiv and Transoperability results, both WRS catalogs, and the current repository search found no matching answer. This is a provisional search, not a guarantee of priority; notably the private/complete indexing of all publication platforms is not claimed. Any later located explicit prior answer should be credited.
* This is a ZFC paper proof of a counterexample to the exact fixed-family definition and the adjacent stated implication, not a claim of a novel probability result, not a general classification of shift-density ideals, not a solution to Q8.2–8.4, and not a Lean-checked or human-peer-reviewed result.
