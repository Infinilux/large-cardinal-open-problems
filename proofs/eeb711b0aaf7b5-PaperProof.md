# At countably cofinal Θ, full Ramsey uniformization stops exactly at Θ

**Question answered.** W. Chan, S. Jackson and N. Trang, *Almost disjoint families under determinacy*, Adv. Math. **437** (2024), 109410, [DOI](https://doi.org/10.1016/j.aim.2023.109410), [author manuscript §6](https://sites.math.unt.edu/~ntrang/almost_disjoint_families_82022.pdf), [November 2023 author version, p. 21](https://par.nsf.gov/servlets/purl/10501534#page=21), Question 6.10. This is a candidate paper proof, not a Lean certification or independent peer review.

**Theorem.** Assume \(\mathsf{AD}^{+}+\mathsf{AD}_{\mathbb R}+V=L(\mathcal P(\mathbb R))\), and \(\operatorname{cf}(\Theta)=\omega\). For every ordinal \(\kappa\),
\[
  \mathsf{RU}(\kappa)\quad\Longleftrightarrow\quad \kappa<\Theta .
\]
In particular, the answer to Question 6.10 is **no**. A single total relation with values among the **bounded at-most-countable subsets of \(\Theta\)** witnesses every failure at \(\kappa\ge\Theta\).

Here \(\Theta\) is the least nonzero ordinal not a surjective image of \(\mathbb R\). In the authors' Definition 5.5, \(\mathsf{RU}(\kappa)\) means that for **every** relation \(R\subseteq [\omega]^\omega\times\mathcal P(\kappa)\) there exist an infinite \(C\subseteq\omega\) and a uniformizer on \(\operatorname{dom}(R)\cap[C]^\omega\). Members of \([C]^\omega\) are increasing sequences. The parameter \(\kappa\) controls the *values*, not the domain. A nonempty fixed stem is not allowed in this statement.

**Proof.** The positive side \(\kappa<\Theta\) is already Fact 5.15 of Chan–Jackson–Trang (under \(\mathsf{AD}^{+}\)); we do not claim it as new.

For the negative direction use the Woodin coding fact explicitly invoked in the authors' proof of Fact 6.9: under the three model hypotheses above, there is a fixed definable class surjection
\[
 \Phi:\mathcal S\times\operatorname{Ord}\longrightarrow V,\qquad
 \mathcal S=\bigcup_{\lambda<\Theta}[\lambda]^{\le\omega}.
\]
Here one can equivalently use the authors' ordinal-definable-from-a-bounded-countable-set-of-ordinals formulation, packing finitely many ordinal parameters and a formula into one ordinal index. Only instances coding functions \(\mathbb R\to\gamma\) are needed. No global choice of witnesses for this surjection is assumed.

Fix a strictly increasing sequence \(\langle\theta_n:n<\omega\rangle\) of nonzero ordinals cofinal in \(\Theta\). For each \(n\), there **exists** a surjection \(\mathbb R\twoheadrightarrow\theta_n\) by definition of \(\Theta\). Let \(\alpha_n\) be the least ordinal \(\alpha\) for which some \(\sigma\in\mathcal S\) has \(\Phi(\sigma,\alpha):\mathbb R\twoheadrightarrow\theta_n\). Put
\[
 X_n=\{\,\sigma\in\mathcal S:\Phi(\sigma,\alpha_n)
                       \text{ is a surjection }\mathbb R\twoheadrightarrow\theta_n\,\}.
\]
These are nonempty sets. Replacement gives the sequence of least ordinal indices, and separation and replacement give the sequence of sets \(X_n\). We have **not** chosen any \(\sigma_n\) or any surjection.

Define the total relation \(R(f,\sigma)\) by \(\sigma\in X_{f(0)}\), for \(f\in[\omega]^\omega\) and \(\sigma\in\mathcal P(\Theta)\). Suppose that \(C=\{c_0<c_1<\cdots\}\) and \(U\) uniformize \(R\) on \([C]^\omega\). For each \(n\), the canonical tail \(f_n(k)=c_{n+k}\) belongs to \([C]^\omega\), so
\[
 \pi_n=\Phi(U(f_n),\alpha_{c_n}):\mathbb R\twoheadrightarrow\theta_{c_n}.
\]
This sequence, unlike a list of arbitrarily selected surjections, is a single set by Replacement. Since the \(c_n\) are unbounded in \(\omega\), the ordinals \(\theta_{c_n}\) are cofinal in \(\Theta\). Hence \((n,x)\mapsto\pi_n(x)\) is a surjection from \(\omega\times\mathbb R\) onto \(\Theta\). Compose with the standard surjection from \(\mathbb R\) onto \(\omega\times\mathbb R\) (decode the initial entry and the remaining coordinates in Baire space). This contradicts the definition of \(\Theta\).

Thus \(\mathsf{RU}(\Theta)\) fails. The very same relation viewed in \([\omega]^\omega\times\mathcal P(\kappa)\), \(\kappa\ge\Theta\), still has the same possible answers: any uniformizer for it would be a uniformizer at \(\Theta\). This proves the asserted exact threshold. \(\square\)

**Why the neighborhood result survives.** On a neighborhood with nonempty fixed stem \(s\), the first entry is \(s(0)\). Any one element of \(X_{s(0)}\), whose existence requires no choice axiom, is a constant selector there. Thus this obstruction distinguishes exactly the quantifier changed in the authors' Fact 6.9(2). Together with their Fact 6.9(1), the theorem also classifies the global principle in this setting: uniformization holds at every ordinal if \(\operatorname{cf}(\Theta)>\omega\), and precisely below \(\Theta\) if \(\operatorname{cf}(\Theta)=\omega\). This does not answer the separate maximal almost-disjoint-family Questions 5.14 or 6.6, or claim a new consistency theorem for the hypotheses.


**Priority check (29 December 2026).** The authors' available manuscript states Question 6.10 explicitly. Targeted public work searches and direct Hexagon metadata searches for the exact title, DOI and Ramsey uniformization did not locate a matching solution; a repository phrase search also found no existing manuscript. Such searches are not exhaustive and do not establish priority.


## Strengthening: only \(\mathsf{AD}^{+}\) is needed for the cutoff at countably cofinal \(\Theta\)

**Corollary.** If \(\mathsf{AD}^{+}\) holds and \(\operatorname{cf}(\Theta)=\omega\), then for every ordinal \(\kappa\), \(\mathsf{RU}(\kappa)\) holds precisely when \(\kappa<\Theta\). We no longer assume \(\mathsf{AD}_{\mathbb R}\) or \(V=L(\mathcal P(\mathbb R))\). The negative witness below takes values in **bounded subsets** of \(\Theta\); unlike the proof under the original model hypotheses, these subsets are not asserted to be countable.

**Coding input.** Under \(\mathsf{AD}+\mathsf{DC}_{\mathbb R}\), Woodin’s local-code theorem says every \(\infty\)-Borel \(A\subseteq\mathbb R\) has a \(\delta_A\)-Borel code, where \(\delta_A\) is the supremum of lengths of prewellorderings Wadge below \(A\) or its complement and \(\delta_A<\Theta\). See P. Larson, [*An introduction to AD⁺*, Theorem 6.7 and the paragraph following it](https://paulblarson.github.io/Tutorial_AD_plus.pdf#page=14), with infinitary propositional coding in Definitions 6.1–6.2 and the paragraph immediately afterward. In \(\mathsf{AD}^{+}\) every set of reals is \(\infty\)-Borel. Thus every individual set of reals has a code by a bounded subset of \(\Theta\). For explicit size control, place its resulting formula in \(\mathcal L_{\lambda,0}\) for an infinite initial ordinal \(\lambda<\Theta\) of size at least \(|\delta_A|\), reindexing a \(\delta_A\)-indexed connective by \(\lambda\) via a single bijection if necessary. The syntax tree consists of finite sequences of child indices in \(\lambda\). Its nodes, operation types and natural-number atomic labels can therefore be encoded in a subset of \(\lambda\), using canonical ordinal pairing and finite-sequence coding; for infinite initial \(\lambda\) these codes stay below \(\lambda\). Equivalently one can allow the code to carry \(\lambda\) as an ordinal tag, in which case the result is still bounded below the limit cardinal \(\Theta\). Decoding and evaluating valid syntax trees is uniform by well-founded recursion. Fix the usual coding of pairs of reals by single reals (with the usual standard Baire/Cantor coding if needed).

**Proof.** Fix nonzero ordinals \(\theta_n\) strictly increasing to \(\Theta\). For each \(n\) let \(Y_n\) consist of **all** valid bounded codes below \(\Theta\) whose interpreted real set codes a prewellordering of all of \(\mathbb R\) of length \(\theta_n\). Each \(Y_n\) is nonempty: *for this one \(n\)* there is a surjection \(\mathbb R\twoheadrightarrow\theta_n\); its comparison relation is a prewellordering of exactly that length, and the coding input applies to its graph. We did not select any sequence of surjections or codes. Formation of the sets \(Y_n\) is uniform by Separation.

If \(R(f,S)\iff S\in Y_{f(0)}\) had a uniformizer \(U\) on \([C]^\omega\), let \(c_n\) enumerate \(C\) increasingly and \(f_n(k)=c_{n+k}\). Decode \(U(f_n)\) to a prewellordering of length \(\theta_{c_n}\). Its unique canonical rank map sends \(x\) to the order type of the strict initial segment below its equivalence class in the wellordered quotient; it is a surjection from \(\mathbb R\) to \(\theta_{c_n}\), with **no choice of class representatives**. Replacement supplies the sequence of these maps. Their disjoint union again surjects \(\omega\times\mathbb R\), hence \(\mathbb R\), onto \(\Theta\), a contradiction. The positive side is still Chan–Jackson–Trang, Fact 5.15. \(\square\)

Solovay’s older characterization of dependent choice under \(\mathsf{AD}_{\mathbb R}\) in \(L(\mathcal P(\mathbb R))\) is related (see Larson, §11, final paragraph). The failure of full dependent choice alone is not a counterexample to \(\mathsf{RU}(\Theta)\); the displayed total relation gives the requisite witness. This corollary strengthens the same answer to Question 6.10 and is not another solved question.

Additional priority check: public WRS metadata catalog (13,749 records) returned no match on exact title, DOI, phrase or author-manuscript identifier; this is a bounded metadata search, not proof of novelty.
