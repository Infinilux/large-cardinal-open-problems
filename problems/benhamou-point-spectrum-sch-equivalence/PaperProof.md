# Singular-cardinal arithmetic exactly controls a point-spectrum question

**Candidate paper proof, for independent review.**

## Statement and question

For a directed partially ordered set \(P\), its point (Tukey) spectrum is
\[
\operatorname{Sp}_T(P)=\{\rho\in\mathrm{Reg}:\rho\leq_T P\}.
\]
Tom Benhamou, *Scales in the Point Spectrum*, [arXiv:2603.00305v1, §3.1, Question 3.16, p. 12](https://arxiv.org/pdf/2603.00305v1#page=12), asks whether ZFC forces the following implication for singular \(\lambda\): if its cofinality is omitted from the spectrum of a directed set but that spectrum is cofinal below \(\lambda\), must \(\lambda^+\) belong to the spectrum? We give a negative relative-consistency answer, and moreover an exact ZFC characterization of that implication at every strong-limit singular cardinal.

**Theorem.** Let \(\lambda\) be a strong-limit singular cardinal, and let \(\theta=\operatorname{cf}(\lambda)\). The following are equivalent:

1. \(2^\lambda=\lambda^+\).
2. For every directed set \(P\), if \(\theta\notin\operatorname{Sp}_T(P)\) and \(\operatorname{Sp}_T(P)\cap\lambda\) is unbounded in \(\lambda\), then \(\lambda^+\in\operatorname{Sp}_T(P)\).

In fact the implication (1) to (2) works for *any* singular cardinal with \(\lambda^\theta=\lambda^+\), without strong-limitness. If (1) fails at a strong-limit singular \(\lambda\), there is a progressive product \(P=\prod_{i<\theta}\tau_i\), ordered pointwise, where \((\tau_i)\) is a strictly increasing cofinal sequence of regular cardinals below \(\lambda\), with:
\[
\theta\notin\operatorname{Sp}_T(P),\qquad
\{\tau_i:i<\theta\}\subseteq\operatorname{Sp}_T(P),\qquad
\operatorname{Sp}_T(P)\setminus\lambda=\{\lambda^{++}\},
\qquad \chi(P)=\lambda^{++}.
\]
Here \(\lambda\) itself is singular, so is not in the point spectrum. If \(\theta=\omega\), the spectrum is exactly \(\{\tau_n:n<\omega\}\cup\{\lambda^{++}\}\).

In particular, a universal affirmative answer to Question 3.16 would imply the Singular Cardinals Hypothesis (SCH) at all singular strong-limit cardinals. A classical forcing model of failure of SCH provides a counterexample. The negative assertion is relative to the consistency of such a failure, not a claim that ZFC alone proves the existence of the counterexample. The theorem does not characterize the consistency strength of a counterexample at non-strong-limit singular cardinals.

## 1. The Tukey witness convention

For an infinite regular cardinal \(\rho\), \(\rho\leq_T P\) exactly when there exists a sequence \((p_\alpha)_{\alpha<\rho}\) in \(P\) such that every subfamily indexed by a subset of \(\rho\) of cardinality \(\rho\) is unbounded in \(P\). This follows from the characterization of the Tukey relation by unboundedness-preserving maps from \(\rho\) into \(P\): the unbounded subsets of the regular ordinal \(\rho\) are just its subsets of cardinality \(\rho\). Thus \(\rho\notin\operatorname{Sp}_T(P)\) if and only if every \(\rho\)-indexed sequence in \(P\) has a \(\rho\)-indexed bounded subsequence. Repeated values in a sequence cause no issue. This convention is the one used by Benhamou; see also T. Gilton, *PCF Theory and the Tukey Spectrum*, Proposition 2.5 and Definition 2.6, [Fund. Math. 265 (2024), 15–33, DOI 10.4064/fm254-1-2024](https://doi.org/10.4064/fm254-1-2024), [arXiv:2211.13361](https://arxiv.org/abs/2211.13361).

If \(\rho\in\operatorname{Sp}_T(P)\), every cofinal subset of \(P\) has cardinality at least \(\rho\). Indeed, assume \(C\subseteq P\) is cofinal and \(|C|<\rho\). For each \(\alpha<\rho\) choose \(c_\alpha\in C\) above \(p_\alpha\). Regularity implies that some fixed \(c\in C\) occurs as \(c_\alpha\) for \(\rho\)-many indices, contradicting the Tukey witness. In particular every \(\rho\in\operatorname{Sp}_T(P)\) satisfies \(\rho\leq\chi(P)\), where \(\chi(P)\) denotes the least cardinality of a cofinal subset of \(P\).

## 2. The affirmative implication under \(\lambda^\theta=\lambda^+\)

Suppose \(\lambda\) is any singular cardinal with \(\theta=\operatorname{cf}(\lambda)\) and \(\lambda^\theta=\lambda^+\). Let \(P\) be a directed set satisfying the antecedent of (2).

Choose a strictly increasing sequence \((\tau_i)_{i<\theta}\) of regular cardinals in \(\operatorname{Sp}_T(P)\cap\lambda\), cofinal in \(\lambda\), and all strictly above \(\theta\). This is possible by unboundedness and the definition of \(\theta\). Put \(R=\prod_{i<\theta}\tau_i\). Write \(f<^*g\) for the relation that \(f(i)<g(i)\) for all sufficiently large \(i<\theta\).

We first verify directly that \(R\) has a \(<^*\)-increasing cofinal sequence of length \(\lambda^+\). Let \(F\subseteq R\) have size at most \(\lambda\); enumerate its elements as \((h_\alpha)_{\alpha<\lambda}\), allowing repetitions and adding the zero function as needed. Let
\[
\gamma_i=\max\{\theta,\sup_{j<i}\tau_j\}.
\]
Then \(\gamma_i<\tau_i\) by regularity of \(\tau_i>\theta\), and the \(\gamma_i\) form a nondecreasing cofinal sequence in \(\lambda\). The function
\[
g(i)=\sup_{\alpha<\gamma_i}(h_\alpha(i)+1)
\]
is a member of \(R\), again by regularity, and \(h<^*g\) for each \(h\in F\). Since \(|R|\leq\lambda^\theta=\lambda^+\), enumerate \(R\) as a \(\lambda^+\)-indexed sequence allowing repetitions. By recursion on \(\beta<\lambda^+\), choose \(f_\beta\in R\) eventually strictly above the \(\beta\)-th enumerated function and all earlier \(f_\xi\) (there are at most \(\lambda\) functions to dominate at each step). This gives the desired scale.

For each \(i<\theta\), select a Tukey witness \((p^i_\alpha)_{\alpha<\tau_i}\) in \(P\). For each \(\beta<\lambda^+\), use \(\theta\notin\operatorname{Sp}_T(P)\) on the \(\theta\)-indexed sequence \((p^i_{f_\beta(i)})_{i<\theta}\): there is \(I_\beta\in[\theta]^\theta\) such that the corresponding subsequence has a common upper bound \(q_\beta\in P\). In particular \(I_\beta\) is unbounded in \(\theta\).

We claim \((q_\beta)_{\beta<\lambda^+}\) is a Tukey witness. Otherwise there are \(J\in[\lambda^+]^{\lambda^+}\) and \(q\in P\) above \(q_\beta\) for every \(\beta\in J\). For each \(i<\theta\), set
\[
E_i=\{f_\beta(i):\beta\in J,\ i\in I_\beta\}\subseteq\tau_i.
\]
Each \(E_i\) is bounded in \(\tau_i\). Otherwise regularity implies \(|E_i|=\tau_i\), and all the corresponding \(p^i_\alpha\), \(\alpha\in E_i\), are below \(q\), contradicting the \(i\)-th Tukey witness. Choose \(h(i)<\tau_i\) strictly above every member of \(E_i\) (take 0 when it is empty). By cofinality and increasingness of the scale, and because \(J\) is cofinal in \(\lambda^+\), some \(\beta\in J\) satisfies \(h<^*f_\beta\). Since \(I_\beta\) is unbounded, choose \(i\in I_\beta\) with \(h(i)<f_\beta(i)\). But \(f_\beta(i)\in E_i\), contrary to the definition of \(h\). This establishes \(\lambda^+\in\operatorname{Sp}_T(P)\).

The scale-to-spectrum part of this argument is the bounded-ideal instance of Benhamou's Theorem 3.15 in the source paper, given explicitly here to check the hypothesis of non-cohesiveness. For \(I=J^{bd}_\theta\), \(I^+=[\theta]^\theta\), so non-\(I\)-cohesiveness is precisely \(\theta\notin\operatorname{Sp}_T(P)\). In the strong-limit case, the standard cardinal-arithmetic equality \(\lambda^\theta=2^\lambda\) follows by expressing each subset of \(\lambda\) by its restrictions to \(\theta\) bounded segments (each of which has fewer than \(\lambda\) possible subsets), and the reverse inequality \(\lambda^\theta\le2^\lambda\) is immediate. Hence (1) implies (2).

## 3. Product counterexample at every failure of SCH

We use the following published PCF theorem of Shelah. In *A polarized partition relation and failure of GCH at singular strong limit*, Fund. Math. **155** (1998), 153–160, [Sh:586, Theorem 1.4 (printed p. 155) and application at printed p. 156](https://shelah.logic.at/files/203599/Sh-586.pdf#page=3), he explicitly uses this consequence: if \(\lambda\) is strong limit singular and \(2^\lambda>\lambda^+\), then there is a strictly increasing sequence \((\tau_i)_{i<\theta}\) of regular cardinals cofinal in \(\lambda\) with
\[
\operatorname{tcf}(\prod_{i<\theta}\tau_i, <_{J^{bd}_\theta})=\lambda^{++}.
\]
The bound includes the equality case \(2^\lambda=\lambda^{++}\): see specifically the proof of his Theorem 2.1, p. 156, where this application is made with \(\lambda\) in our notation denoted \(\mu\), the scale length \(\mu^{++}\le2^\mu\), and both countable and uncountable cofinality allowed. Discarding a bounded initial part of the sequence if necessary, we may assume \(\tau_i>\theta\) for all \(i<\theta\), without changing the cofinality of the eventual product. This is the only external PCF input used for the negative implication. As a concrete alternative witness for the relative counterexample, Gitik, *On spectrum of strongly uniform ultrafilters over a singular cardinal*, [§2, p. 2](https://www.math.tau.ac.il/~gitik/str-spectrum2.pdf#page=2), explicitly constructs a model of a strong-limit \(\aleph_\omega\) with an eventual product of cofinal regulars having scale length \(\aleph_{\omega+2}\), under GCH and a \((\kappa,\kappa^{++})\)-extender. Wu, [arXiv:2611.17643, Lemma 2 and following application](https://arxiv.org/pdf/2611.17643v1#page=2), also records the existence of that scale.

In fact, let \(\delta>\lambda\) be any regular cardinal that is the true cofinality of such an eventual product. Define
\[
P=(\prod_{i<\theta}\tau_i,\leq),
\quad f\leq g\iff (\forall i<\theta)f(i)\leq g(i).
\]
This is pointwise order, **not** order modulo an ideal. Let \((f_\beta)_{\beta<\delta}\) be the given \(<^*\)-scale.

**(a) Cofinal spectrum below \(\lambda\), with cofinality omitted.** For each \(i<\theta\), the functions which take value \(\alpha<\tau_i\) at coordinate \(i\) and 0 elsewhere form a Tukey witness at \(\tau_i\), since no \(\tau_i\)-sized subset of its values can be bounded by an ordinal below \(\tau_i\). On the other hand, every \(\theta\) functions in \(P\) have a common **pointwise** upper bound, taking coordinatewise suprema, as all factors are regular and bigger than \(\theta\). Hence \(\theta\notin\operatorname{Sp}_T(P)\).

**(b) Every regular cardinal strictly between \(\lambda\) and \(\delta\) is omitted.** Fix regular \(\sigma\) with \(\lambda<\sigma<\delta\) and any \(\sigma\)-indexed family \((g_\alpha)_{\alpha<\sigma}\) in \(P\). Choose for each \(g_\alpha\) a scale index dominating it eventually. Since \(\delta\) is regular, all these indices are strictly below a single \(\beta<\delta\). Thus \(g_\alpha<^*f_\beta\) for all \(\alpha\). Choose a cutoff \(i_\alpha<\theta\) above which this inequality holds. As \(\theta<\sigma\) and \(\sigma\) is regular, some common cutoff \(i_0\) works on a set \(X\subseteq\sigma\) of size \(\sigma\).

There are strictly fewer than \(\lambda\) possible restrictions to \(i<i_0\). Indeed, choose an infinite cardinal \(\rho<\lambda\) above \(\theta\) and the supremum of the \(\tau_i\) for \(i<i_0\). Then the number of prefixes is at most \(\rho^{|i_0|}\le2^\rho<\lambda\), using strong-limitness and \(|i_0|\le\rho\). Thin \(X\) further to a set \(Y\) of size \(\sigma\) on which the restrictions to \(i<i_0\) coincide, using regularity of \(\sigma>\lambda\). The function that has this common prefix and agrees with \(f_\beta\) on the remaining coordinates is a pointwise upper bound for \((g_\alpha)_{\alpha\in Y}\). This witnesses \(\sigma\notin\operatorname{Sp}_T(P)\).

**(c) The only regular member of the spectrum above \(\lambda\) is \(\delta\), and \(\chi(P)=\delta\).** The scale itself is a Tukey witness at \(\delta\) for pointwise order: if a subset indexed by \(\delta\) many indices had a pointwise upper bound \(h\), the indices would be cofinal and the increasing scale would eventually dominate \(h\), contradicting the asserted upper bound. Consequently \(\chi(P)\ge\delta\) by §1. Conversely every member of \(P\) is eventually dominated by some scale member. Take all modifications of all the scale members on bounded initial segments. This is a pointwise cofinal family, of cardinality at most \(\delta\cdot\lambda=\delta\), because there are \(\theta\) possible cutoffs and fewer than \(\lambda\) possible prefixes at any fixed cutoff, as in (b). Thus \(\chi(P)=\delta\). By §1 this excludes all cardinals above \(\delta\) from the spectrum.

**(d) If \(\theta=\omega\), the spectrum below \(\lambda\) is exactly \(\{\tau_n:n<\omega\}\).** Let \(\sigma<\lambda\) be infinite regular, different from all the \(\tau_n\), and take a \(\sigma\)-indexed sequence in \(P\). There is a least \(n_0<\omega\) with \(\tau_{n_0}>\sigma\). Below \(n_0\) the factors are all strictly below \(\sigma\), and there are finitely many of them; hence there are fewer than \(\sigma\) joint possible prefixes (one prefix if \(n_0=0\)). By regularity, \(\sigma\)-many members of the sequence share one prefix. At coordinates \(n\ge n_0\) the factor \(\tau_n\) is greater than \(\sigma\) and regular, so the coordinate values of all those members have a supremum below \(\tau_n\). Combining the common prefix and those suprema gives a pointwise bound on a \(\sigma\)-indexed subsequence. This excludes \(\sigma\) as requested.

Now set \(\delta=\lambda^{++}\) using the cited theorem of Shelah. Statements (a) and (b) refute the implication in (2), while (c) and (d) give the stronger spectral information claimed. Together with §2, this proves the exact equivalence.

## 4. Scope and prior literature

The original question asks a ZFC implication on *arbitrary* singular cardinals and directed orders, not just products. The example above answers it negatively in classical relative-consistency models, while the equivalence gives the whole answer at *each* strong-limit singular cardinal; the argument in §2 uses general directed orders, and does not assume a product representation of them. The affirmative implication uses only elementary cardinal arithmetic, the elementary eventual-bounding argument, and the bounded-ideal instance of the source's Theorem 3.15. The negative implication applies Shelah's high-scale theorem and a pointwise bounding argument; neither of those inputs is claimed as new. No assertion of novelty for solving SCH itself, or for the rest of the preprint's separate questions, is made.

Prior literature checked: Benhamou, arXiv:2603.00305v1 (current arXiv version on 30 December 2026), §3.1 Question 3.16, and Theorem 3.15; Benhamou–Jakob, *Stationary Limits of the Point Spectrum*, [arXiv:2610.38947v1](https://arxiv.org/abs/2610.38947), full text including the introduction and final questions, which investigates regular stationary limits and does not give this singular-successor equivalence or refer to Question 3.16 by number; Gilton, *PCF Theory and the Tukey Spectrum*, the main progressive product containment \(\mathrm{pcf}(A)\subseteq\operatorname{spec}(A)\subseteq\mathrm{pcf}(A)\cup\lim(\mathrm{pcf}(A))\) and spectrum/calibre equivalence, credited as relevant general context. The author publication list and web searches for the paper title and "Question 3.16", and combinations of "Tukey spectrum", "point spectrum", "singular cardinals hypothesis", "successor", and "Benhamou" retrieved the source and follow-up but no matching answer. Hexagon query API searches for "Benhamou point spectrum", "Scales in the Point Spectrum", "Tukey spectrum singular cardinal", and "Tukey spectrum SCH" each returned zero indexed works. This is a bounded search (including possible index incompleteness) and not a proof of priority. The present main repository's recursive tree has no matching question by its title or number; the similarly named Benhamou–Weltsch Galvin-threshold Q3.19 audit concerns a different paper.


**Independent audit.** The source question and Theorem 3.15, Shelah's high-scale theorem including the endpoint application in the proof of Theorem 2.1, and both order-theoretic arguments at every cofinality passed independent internal review. This is a candidate paper proof, not a human peer-review or Lean certification.


**Final strengthening.** [The local pseudopower equivalence](PseudopowerEquivalence.md) now treats every singular cardinal: the universal point-spectrum assertion at λ is equivalent to pp(λ)=λ⁺, giving exact global equivalence with Shelah's Strong Hypothesis (SSH). The explicit strong-limit construction in this file remains valid.
