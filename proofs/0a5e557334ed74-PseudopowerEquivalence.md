# Pseudopower exactly characterizes the singular-successor point-spectrum implication

**Supplement to the strong-limit answer to Benhamou, *Scales in the Point Spectrum*, [arXiv:2603.00305v1, Question 3.16, p. 12](https://arxiv.org/pdf/2603.00305v1#page=12), for independent review.** The earlier paper proof established the equivalence with SCH at a strong-limit singular cardinal using explicit high scales. The following gives a local answer at *every* singular cardinal, whether or not it is a strong limit.

## Statement

Let \(\operatorname{Sp}_T(P)\) be the regular cardinals Tukey below a directed set \(P\), and for a singular cardinal \(\lambda\) put \(\theta=\operatorname{cf}(\lambda)\). Write \(Q(\lambda)\) for the universal assertion about directed sets in the source Question 3.16:
\[
\begin{split}
\text{For every directed set }P:\qquad
\theta\notin\operatorname{Sp}_T(P)\ \land\
\sup(\operatorname{Sp}_T(P)\cap\lambda)=\lambda
\quad\Longrightarrow\quad
\lambda^+\in\operatorname{Sp}_T(P).
\end{split}
\]

**Theorem (ZFC).** For every singular cardinal \(\lambda\),
\[
\boxed{\ Q(\lambda)\quad\Longleftrightarrow\quad\operatorname{pp}(\lambda)=\lambda^+\ }.
\]
Consequently the universal positive answer to Benhamou's Question 3.16, over all singular cardinals and all directed sets, is **equivalent in ZFC to Shelah's Strong Hypothesis (SSH)**. Its negation is exactly a failure of SSH, not just a consequence of a failure of SCH. In particular this characterizes the logical strength of the source implication; it does not purport to resolve the separate known problem of calculating the exact large-cardinal consistency strength of the failure of SSH.

At a strong-limit singular cardinal the theorem agrees with the earlier equivalence with SCH: under SCH, \(\lambda^\theta=\lambda^+\) bounds the pseudopower by \(\lambda^+\); if SCH fails then Shelah's high-scale theorem used in the preceding manuscript yields \(\operatorname{pp}(\lambda)\ge\lambda^{++}\). The present proof at arbitrary singulars uses the PCF generator theorem and a theorem of Gilton rather than an arithmetic bound on the sizes of bounded initial products.

## 1. Conventions and standard inputs

For \(A\) a set of infinite regular cardinals, \(A\) is *progressive* when \(|A|<\min A\). Write \(\operatorname{pcf}(A)\) for the possible cofinalities \(\operatorname{cf}(\prod A/F)\) as \(F\) ranges over ultrafilters on \(A\). For a cofinal \(A\subseteq\lambda\) of size \(\theta\), a co-bounded ultrafilter on \(A\) means one containing every tail of \(A\). In the definition of \(\operatorname{pp}(\lambda)\) we take the supremum of cofinalities of such products over cofinal sets of size \(\theta\) and co-bounded ultrafilters. We may discard bounded initial segments to achieve progressiveness. This is the conventional pseudopower (see Shelah [Sh:666, Definition 1.2(4–5), p. 2](https://shelah.logic.at/files/94979/666.pdf#page=2)): if stated with true cofinalities modulo proper ideals extending the bounded ideal, extend the dual filter of the ideal to an ultrafilter. The strictly increasing cofinal sequence modulo the given ideal stays strictly increasing and cofinal modulo the finer ultrafilter, so has the same true cofinality. For the convention additionally requiring the maximum of PCF of the representing domain to be the represented cardinal, see Eisworth, [*The Pseudopower Dichotomy*, Definitions 1.4.1–1.4.2](https://doi.org/10.1017/jsl.2023.1): Lemma 2.2 below justifies this extra requirement by restricting a witnessing ultrafilter to its generator, preserving cofinality and the size of the cofinal domain. Nothing here assumes the identity of \(\operatorname{pp}(\lambda)\) with a power or with a covering number at an arbitrary singular cardinal.

For \(A\) progressive and \(\rho\) a cardinal, define the PCF ideal
\[
J_{<\rho}[A]=\{X\subseteq A: \operatorname{pcf}(X)\subseteq\rho\}.
\]
The displayed definition is understood to include the empty set. It agrees with the definition using ultrafilters on \(A\) that contain \(X\): restrict such an ultrafilter to \(X\), and conversely extend an ultrafilter on the subdomain \(X\) by ignoring \(A\setminus X\). This equivalence also gives monotonicity \(\operatorname{pcf}(X)\subseteq\operatorname{pcf}(A)\) for \(X\subseteq A\).

We use the following published PCF and Tukey facts, as set out in T. Gilton, *PCF theory and the Tukey spectrum*, [Fund. Math. 265 (2024), 15–33, DOI 10.4064/fm254-1-2024](https://doi.org/10.4064/fm254-1-2024), [arXiv:2211.13361v1](https://arxiv.org/pdf/2211.13361v1):

* **PCF directedness:** if \(A\) is progressive, the reduced product \(\prod A/J_{<\rho}[A]\) is \(<\rho\)-directed, i.e. every family of cardinality strictly less than \(\rho\) has an upper bound modulo the ideal (Proposition 2.15).
* **Generators:** for \(\rho\in\operatorname{pcf}(A)\), there is a generator \(G_\rho\subseteq A\) such that \(\max\operatorname{pcf}(G_\rho)=\rho\) and
  \[
  X\in J_{<\rho^+}[A]\quad\Longleftrightarrow\quad X\setminus G_\rho\in J_{<\rho}[A].
  \tag{1}
  \]
  This is Definition 2.16 and Proposition 2.17, with the stated maximum property also used explicitly in the proof of Theorem 3.2.
* **PCF maximum:** \(\max\operatorname{pcf}(A)\) exists and is the pointwise-product cofinality \(\operatorname{cf}(\prod A,\leq)\) (Proposition 2.19).
* **Gilton's spectrum bound:** writing \(\operatorname{spec}(A)=\operatorname{Sp}_T(\prod A,\leq)\),
  \[
  \operatorname{spec}(A)\subseteq\operatorname{pcf}(A)\cup\lim(\operatorname{pcf}(A))
  \tag{2}
  \]
  (Theorem 3.2, also accessible in the [publisher's copy of the preprint](https://www.impan.pl/shop/publication/transaction/download/product/115426?download.pdf=#page=6)). The limit term cannot contain a successor cardinal that is not in \(\operatorname{pcf}(A)\): if \(\rho=\lambda^+\), all cardinals strictly below \(\rho\) are at most \(\lambda\), and so their supremum is at most \(\lambda<\rho\).

We use no unproved coincidence of the two spectra at regular limit cardinals. As in the first paper proof, for any infinite regular \(\rho\), membership in \(\operatorname{Sp}_T(P)\) is equivalent to the existence of a \(\rho\)-indexed sequence \((p_\alpha)\) every \(\rho\)-indexed subsequence of which is unbounded. This is the unboundedness-preserving-map description of the Tukey order; compare Gilton Proposition 2.5.

## 2. Two elementary consequences

**Lemma 2.1 (co-bounded product cofinality lower bound).** Let \(A=(\tau_i)_{i<\theta}\) be a strictly increasing sequence of regulars cofinal in singular \(\lambda\), with all \(\tau_i>\theta\), and \(F\) any co-bounded ultrafilter on \(A\). Then \(\operatorname{cf}(\prod A/F)\ge\lambda^+\).

*Proof.* For any family of at most \(\lambda\) functions, enumerate it as \((h_\alpha)_{\alpha<\lambda}\), permitting repetitions and the zero function for convenience. Put \(\gamma_i=\max\{\theta,\sup_{j<i}\tau_j\}\); these ordinals are nondecreasing cofinal in \(\lambda\) and each is strictly below \(\tau_i\). Then
\[
g(i)=\sup_{\alpha<\gamma_i}(h_\alpha(i)+1)<\tau_i
\]
for each \(i\), by regularity, and every \(h_\alpha\) is eventually strictly below \(g\). Thus its class modulo \(F\) is strictly below the class of \(g\); in particular the family was not cofinal. \(\square\)

**Lemma 2.2 (generator separation).** If \(A\) is progressive, \(\rho\in\operatorname{pcf}(A)\), and \(G\) is its \(\rho\)-generator, then \(\rho\notin\operatorname{pcf}(A\setminus G)\). Every ultrafilter \(F\) on \(A\) with product cofinality \(\rho\) contains \(G\), and every one with product cofinality strictly above \(\rho\) contains \(A\setminus G\).

*Proof.* Put \(C=A\setminus G\). If \(\rho\in\operatorname{pcf}(C)\), choose the \(\rho\)-generator \(D\subseteq C\) for the progressive set \(C\). Its PCF maximum is \(\rho\). Consequently \(D\in J_{<\rho^+}[A]\setminus J_{<\rho}[A]\). But \(D\cap G=\varnothing\), so (1) for the original generator of \(A\) gives \(D\in J_{<\rho}[A]\), a contradiction. If \(F\) with product cofinality \(\rho\) omitted \(G\), it would concentrate on \(C\); restriction would put \(\rho\) into \(\operatorname{pcf}(C)\), contradiction. A product with cofinality strictly larger than \(\rho\) cannot concentrate on \(G\), whose PCF maximum is \(\rho\). \(\square\)

In particular \(\operatorname{pp}(\lambda)\ge\lambda^+\) by Lemma 2.1 and existence of co-bounded ultrafilters in ZFC. To verify also the representation convention of Eisworth noted in §1, given a co-bounded ultrafilter with product cofinality \(\rho\) on a progressive cofinal domain \(A\), Lemma 2.2 says its generator \(G_\rho\) is in the ultrafilter. Restrict the ultrafilter to \(G_\rho\), which is still cofinal, progressive and of size \(\theta\). Its dual ideal extends the bounded ideal there, its reduced product has true cofinality \(\rho\), and \(\rho=\max\operatorname{pcf}(G_\rho)\). This gives a representation in his stated sense. Thus failure of the equality with \(\lambda^+\) means strict inequality.

## 3. The negative implication: any larger pseudopower gives a counterexample

Assume \(\operatorname{pp}(\lambda)>\lambda^+\). Fix a cofinal progressive set \(A\subseteq\lambda\cap\mathrm{Reg}\) of size \(\theta\), and a co-bounded ultrafilter \(F\) on \(A\), for which \(\operatorname{cf}(\prod A/F)>\lambda^+\). Discarding bounded coordinates we may assume \(\min A>\theta\). If the definition of pseudopower starts with increasing cofinal sequences, the discarded set is a bounded initial part; the same choice is possible for the set version because there are \(\theta\) many elements and the filter contains all tails.

If \(\lambda^+\notin\operatorname{pcf}(A)\), put \(B=A\). Otherwise let \(G\) be its \(\lambda^+\)-generator and let \(B=A\setminus G\). By Lemma 2.2, \(B\in F\) and \(\lambda^+\notin\operatorname{pcf}(B)\) in this case too. The set \(B\) is cofinal in \(\lambda\), because \(F\) contains all tails, and is progressive with \(|B|=\theta<\min B\).

Take \(P=(\prod B,\leq)\) with pointwise order. Every \(b\in B\) belongs to its point spectrum by the coordinate Tukey witness; as \(B\) is cofinal in \(\lambda\), so is the spectrum below \(\lambda\). Each factor is regular above \(\theta\), so any \(\theta\)-indexed family has a pointwise upper bound (use the coordinatewise suprema), and thus \(\theta\notin\operatorname{Sp}_T(P)\). By (2) and the fact that \(\lambda^+\) is a successor cardinal, \(\lambda^+\notin\operatorname{Sp}_T(P)\). This is the required negative answer to \(Q(\lambda)\), with no assumption on cardinal exponentiation and no use of a bounded-ideal high-scale theorem.

## 4. The positive implication: the minimal pseudopower suffices

Assume \(\operatorname{pp}(\lambda)=\lambda^+\), and take a directed set \(P\) with \(\theta\notin\operatorname{Sp}_T(P)\) and \(\operatorname{Sp}_T(P)\cap\lambda\) unbounded in \(\lambda\). Choose a strictly increasing sequence \(A=(\tau_i)_{i<\theta}\) of regular cardinals of that spectrum, cofinal in \(\lambda\), all larger than \(\theta\). Let \(F\) be any ultrafilter on \(A\) extending its co-bounded filter. Lemma 2.1 and the pseudopower assumption give \(\operatorname{cf}(\prod A/F)=\lambda^+\). By Lemma 2.2 the \(\lambda^+\)-generator \(B\subseteq A\) belongs to \(F\). In particular \(B\) is cofinal in \(\lambda\) with order type \(\theta\), and satisfies \(\max\operatorname{pcf}(B)=\lambda^+\).

Re-enumerate \(B\) in increasing order as \((b_i)_{i<\theta}\), and transport the PCF ideal \(J_{<\lambda^+}[B]\) to an ideal \(I\) on \(\theta\) by this bijection. The following inclusion is crucial:
\[
I\subseteq J^{bd}_\theta.
\tag{3}
\]
To prove this, suppose \(X\subseteq\theta\) is unbounded. Then \(C=\{b_i:i\in X\}\) has order type \(\theta\) and is cofinal in \(\lambda\). With any co-bounded ultrafilter on \(C\), Lemma 2.1 gives product cofinality at least \(\lambda^+\). Thus \(C\notin J_{<\lambda^+}[B]\), and \(X\notin I\), proving (3). We do **not** assert the reverse inclusion; bounded subsets might have large PCF maxima when \(\lambda\) is not a strong limit.

By PCF directedness, every at-most-\(\lambda\)-sized family in \(\prod_{i<\theta}b_i\) has an upper bound modulo \(I\). The PCF maximum theorem gives a pointwise cofinal family of size \(\lambda^+\) in this product. Recursively along \(\lambda^+\) dominate all earlier choices and the next pointwise cofinal-family member modulo \(I\), and increase the resulting function by 1 at every coordinate to make domination strict modulo \(I\). Every factor is an infinite regular cardinal, so the increment remains below that factor. This constructs a strict increasing \(I\)-cofinal sequence \((f_\beta)_{\beta<\lambda^+}\), in the sense
\[
f_\beta<_I f_\gamma\ (\beta<\gamma),\qquad
(\forall g\in\prod_{i<\theta}b_i)(\exists\beta<\lambda^+)\ g<_I f_\beta,
\]
where \(g<_I f\) means that \(\{i:g(i)\ge f(i)\}\in I\). The ideal is proper since \(\max\operatorname{pcf}(B)=\lambda^+\). The construction does not require \(I\) to contain all bounded subsets or to be complete.

We now apply the PCF-to-spectrum mechanism (Benhamou's Theorem 3.15). For transparency we give its short argument with the exact ideal here. For each \(i<\theta\), let \((p^i_\alpha)_{\alpha<b_i}\) witness \(b_i\in\operatorname{Sp}_T(P)\). For each \(\beta<\lambda^+\), the omission of \(\theta\) from the spectrum ensures that the \(\theta\)-indexed sequence \((p^i_{f_\beta(i)})_{i<\theta}\) has a bounded subsequence indexed by a set \(X_\beta\in[\theta]^\theta\); choose an upper bound \(q_\beta\in P\). By (3), \(X_\beta\in I^+\). In the source's terminology this is precisely the required failure of \(I\)-cohesiveness. It holds for all \(\theta\)-indexed sequences, not just these particular ones.

Suppose the sequence \((q_\beta)_{\beta<\lambda^+}\) had a bounded subsequence indexed by \(Z\in[\lambda^+]^{\lambda^+}\), with common upper bound \(q\). For each \(i<\theta\) the set
\[
E_i=\{f_\beta(i):\beta\in Z,\ i\in X_\beta\}
\]
must be bounded in \(b_i\); otherwise \(b_i\)-many of the \(i\)-th Tukey-witness terms are below \(q\). Choose \(g(i)<b_i\) strictly above all members of \(E_i\) (or 0 if empty). The \(I\)-scale is increasing and cofinal, so its subsequence indexed by \(Z\), which is cofinal in the regular ordinal \(\lambda^+\), also dominates \(g\) modulo \(I\). Choose \(\beta\in Z\) with \(g<_I f_\beta\). Since \(X_\beta\in I^+\), some \(i\in X_\beta\) satisfies \(g(i)<f_\beta(i)\). But \(f_\beta(i)\in E_i\), a contradiction. Hence \((q_\beta)\) is the desired Tukey witness and \(\lambda^+\in\operatorname{Sp}_T(P)\).

This proves \(Q(\lambda)\) under the minimal pseudopower, and completes both directions of the theorem. \(\square\)

## 5. Scope, consequences, and citations

The local condition here is genuinely \(\operatorname{pp}(\lambda)=\lambda^+\), with no assumption that all smaller singulars satisfy SSH, no GCH or SCH assumption, no identity of the pseudopower with a covering number, and no use of the unresolved cov-vs-pp conjecture. For the affirmative direction the PCF ideal may be a *subideal* of the bounded ideal, which is enough by (3). For the negative direction the removed generator can have unbounded support and no bound on the cardinality of prefix products is needed, by Gilton's spectrum theorem at a successor cardinal.

SSH is conventionally the statement that \(\operatorname{pp}(\lambda)=\lambda^+\) for every singular cardinal; see P. Matet, *Large cardinals and covering numbers*, Fund. Math. 205 (2009), 45–75, [DOI 10.4064/fm205-1-3](https://doi.org/10.4064/fm205-1-3), Definition before Corollary 3.6 and Corollary 3.6. Matet also records the consistency of SSH with failure of GCH and of SCH with failure of SSH; consequently an affirmative global answer to Question 3.16 is stronger than SCH, not merely equivalent to SCH as a global principle. The exact consistency-strength problem for failure of SSH is separate and is not decided here. A concrete negative model with failure of SCH and an explicit spectrum was already established in the companion strong-limit proof, which may be read independently.

All PCF generator, directedness, maximum and progressive spectrum results above are credited to the established literature, and the scale-to-spectrum argument is credited to Benhamou's Theorem 3.15. The contribution is to combine them to identify *exactly* the local and global principles at stake in his original Question 3.16. The bounded literature check for the companion draft (source arXiv v1, subsequent Benhamou–Jakob paper, Gilton's paper, author's publication list, web and Hexagon) found no matching answer. Further checks of sources for SSH equivalences (Matet 2009, recent accounts of Shelah's Strong Hypothesis) support the formal meaning of SSH but yielded no matching Tukey implication. This is not a claim of exhaustive priority. The present supplement answers the same question more strongly than the companion proof, not a second separately numbered question.


**Independent audit.** A second reader checked the standard Sh:666 definition (including the progressive domain and ideal formulation), Eisworth's generator convention, Gilton's three PCF propositions and spectrum theorem, and the positive and negative directions at arbitrary singular cardinals. Internal review passed; no Lean or human peer review.
