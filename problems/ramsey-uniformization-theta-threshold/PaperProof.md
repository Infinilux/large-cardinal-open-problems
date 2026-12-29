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
