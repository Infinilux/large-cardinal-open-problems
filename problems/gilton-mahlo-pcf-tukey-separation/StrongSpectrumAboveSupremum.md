# A possible cofinality need not occur in the strong spectrum above the supremum

**Source.** Thomas Gilton, *PCF theory and the Tukey spectrum*, Fundamenta Mathematicae 265 (2024), 15–33, [DOI 10.4064/FM254-1-2024](https://doi.org/10.4064/FM254-1-2024), Question 6.4 of §6, also [arXiv:2211.13361v1, PDF p.16](https://arxiv.org/pdf/2211.13361v1#page=16). It asks whether, for every set \(A\) of regular cardinals without a maximum, ZFC proves
\[
\operatorname{spec}(A)\setminus\sup(A)\subseteq\operatorname{spec}^*(A).
\]
The exact statement is retained in the published PDF, p.16. The following answers it negatively, conditional only on the consistency of a supercompact cardinal. This is separate from the constructible Mahlo counterexample to Questions 6.1 and 6.3: the cardinal witnessing failure below is itself a member of \(\operatorname{pcf}(A)\) and is *strictly above* \(\sup(A)\).

**Theorem.** Suppose there is a supercompact cardinal. Then there is a set-forcing extension with a set \(A\) of infinite regular cardinals, without a maximum, and a regular cardinal \(\lambda>\sup(A)\) such that
\[
\lambda\in\operatorname{pcf}(A)\subseteq\operatorname{spec}(A),
\qquad \lambda\notin\operatorname{spec}^*(A).
\]
No GCH assumption is needed in the ground. This does not settle the analogous restriction to progressive sets.

Recall Gilton Definitions 2.6, 2.8, 2.10 and 5.2. For a set \(D\) of infinite regular cardinals let \(P_D=\prod_{d\in D}d\) with pointwise domination. A regular cardinal \(\lambda\) belongs to \(\operatorname{spec}^*(A)\) if there is \(F\subseteq P_A\) of size \(\lambda\) such that, for every \(F'\in[F]^\lambda\),
\[
\{a\in A:\{f(a):f\in F'\}\text{ is unbounded in }a\}
\]
is unbounded in \(\sup(A)\). The ordinary spectrum asks only that this set of coordinates be nonempty. Possible cofinalities are cofinalities of ultrafilter-reduced products; Gilton Lemma 2.12 gives \(\operatorname{pcf}(A)\subseteq\operatorname{spec}(A)\) for every \(A\), not just progressive ones.

## 1. A measurable-cardinal input

We use Kenta Tsukuura, *Prikry-type forcing and the set of possible cofinalities*, [arXiv:2201.02322v1](https://arxiv.org/pdf/2201.02322v1#page=1), Theorem 1.3(1), which explicitly states that if \(\kappa\) is measurable, then
\[
\operatorname{pcf}(\kappa\cap\mathrm{Reg})=(2^\kappa)^+\cap\mathrm{Reg}.
\tag{1}
\]
In particular every regular \(\lambda\) with \(\kappa<\lambda\leq 2^\kappa\) is represented, without progressiveness. Tsukuura also explicitly uses Laver indestructibility to force a supercompact cardinal with an arbitrarily large power set in the illustration preceding Corollary 1.5; our argument stops before the Prikry step of that illustration.

For completeness, the direction of (1) used here has a short direct proof. Let \(U\) be a normal measure on \(\kappa\) and let \(j:W\to N\) be the well-founded ultrapower in the universe under consideration, \(W\). Then \(N^\kappa\subseteq N\). It follows that every \(W\)-subset of \(\kappa\) belongs to \(N\); thus the cardinality of this set as computed by \(N\) is an ordinal at least \((2^\kappa)^W\). Since \(N\models\text{“}j(\kappa)\text{ is inaccessible”}\), we have
\[
\lambda\leq (2^\kappa)^W\leq(2^\kappa)^N<j(\kappa).
\]
Because \(\lambda\) is a regular cardinal in \(W\), it is a regular cardinal in the transitive inner model \(N\) as well. Let \(B=\kappa\cap\mathrm{Reg}^W\), with only infinite regular cardinals included. We may choose \(g:\kappa\to B\) with \([g]_U=\lambda\): any representative for \(\lambda\in j(B)\) has values in \(B\) on a measure-one set, and can be trimmed by assigning a fixed member of \(B\) elsewhere.

The function \(g\) is not constant modulo \(U\), since a constant below \(\kappa\) represents an ordinal below \(\kappa\) and \(\lambda>\kappa\). Normality permits making it injective on a measure-one set. In detail, the function assigning to \(\xi\) the least ordinal \(\eta\leq\xi\) with \(g(\eta)=g(\xi)\) is regressive wherever \(\xi\) is not the first occurrence of its value. If that set were measure one, normality would make the least-occurrence function constant on a measure-one subset, and hence \(g\) constant there. Thus the set \(Y\in U\) of first occurrences has injective \(g\restriction Y\).

Put \(D=g_*U\), an ultrafilter on \(B\). Composition with \(g\) induces an order isomorphism
\[
P_B/D\longrightarrow\{[h]_U:[h]_U<[g]_U\},\quad [f]_D\longmapsto[f\circ g]_U.
\]
Preservation and reflection of comparison follow from the definition of \(g_*U\). Surjectivity follows because any class on the right has a representative \(h\) taking values below \(g(\xi)\) on a measure-one subset of \(Y\); there define \(f(g(\xi))=h(\xi)\) and assign value zero to the remaining coordinates in \(B\). Injectivity of \(g\restriction Y\) makes this a function, and the composition represents the same class. The right-hand order is exactly the ordinal \(\lambda\) in the collapsed ultrapower. Its cofinality in \(W\) is \(\lambda\), so \(\lambda\in\operatorname{pcf}(B)\). This reproves exactly the needed part of Tsukuura's theorem (and follows his proof in §3).

## 2. Make the lower product large without increasing the tail's cofinality

By Laver's indestructibility theorem, first pass to a universe \(V\) in which a supercompact cardinal \(\kappa\) is indestructible under \(<\kappa\)-directed closed set forcing. This preparation requires only the existence of a supercompact cardinal. All ordinals and cardinal successors in the rest of this paragraph are computed in the prepared model \(V\).

Set
\[
\mu=\kappa^{+\omega},\qquad C=\{\kappa^{+n}:1\leq n<\omega\}.
\]
Thus \(C\) is a countable set of regular cardinals strictly above \(\kappa\) with supremum \(\mu\) and no maximum. Let \(\sigma=|P_C|^V\) and choose a regular cardinal \(\lambda>\max\{\sigma,\mu\}\) in \(V\), for example its successor cardinal. This choice avoids any cardinal-arithmetic assumption (if GCH holds at \(\mu\), \(\lambda=\mu^{++}\) suffices).

Force over \(V\) with \(\mathbb Q=\operatorname{Add}(\kappa,\lambda)\), the partial binary functions on \(\lambda\times\kappa\) of size less than \(\kappa\), ordered by extension. The union of a \(<\kappa\)-sized directed family is a condition, so this poset is \(<\kappa\)-directed closed. It is \(\kappa^+\)-cc by the generalized delta-system lemma and \(\kappa^{<\kappa}=\kappa\) in \(V\), which holds because \(\kappa\) is inaccessible. Hence \(\mathbb Q\) preserves cardinals: closure preserves cardinals and cofinalities up to \(\kappa\), and the \(\kappa^+\)-cc preserves all greater cardinals and regular cofinalities at least \(\kappa^+\). The cardinal \(\lambda\) remains regular, the members of \(C\) remain regular, and \(\mu\) is still their supremum. Writing \(W=V[G]\), the forcing adds \(\lambda\) distinct subsets of \(\kappa\) (use the usual dense separation of each pair of coordinates), so \(W\models 2^\kappa\geq\lambda\). Laver indestructibility guarantees that \(\kappa\) remains supercompact, hence measurable.

The crucial elementary tail bound is the following:
\[
(P_C)^V\text{ is pointwise cofinal in }(P_C)^W.\tag{2}
\]
Indeed, suppose \(p\in\mathbb Q\) forces that \(\dot f\in P_C\). For each \(c\in C\), choose a maximal antichain below \(p\) deciding \(\dot f(c)\). There are at most \(\kappa\) members of this antichain, since \(\mathbb Q\) is \(\kappa^+\)-cc. Every value it decides is below \(c\), and \(c\) is regular and greater than \(\kappa\) in \(V\). Hence in \(V\) we may set \(b(c)\) to be the successor of the supremum of the decided values, which is still below \(c\). Carry out these choices in \(V\) for all \(c\in C\). The resulting \(b\in (P_C)^V\) satisfies \(p\Vdash\forall c\in C\,\dot f(c)<b(c)\). This proves (2) for every actual \(f\in (P_C)^W\) by the truth lemma. In particular the tail has a pointwise cofinal set of size at most \(\sigma<\lambda\) in \(W\). This conclusion is about cofinality, not the cardinality of the entire new product.

## 3. The witness to Question 6.4

Work in \(W\). Put \(B=\kappa\cap\mathrm{Reg}\), using infinite regulars, and \(A=B\cup C\). We have \(\sup(A)=\mu<\lambda\), and \(A\) has no maximum because \(C\) has none. By (1), \(\lambda\in\operatorname{pcf}(B)\). Extend the witnessing ultrafilter on \(B\) to \(A\) by concentrating on \(B\): the reduced product does not change, since restriction to the measure-one set \(B\) is an order isomorphism. Therefore \(\lambda\in\operatorname{pcf}(A)\subseteq\operatorname{spec}(A)\).

Suppose for contradiction that \(F\subseteq P_A\) of size \(\lambda\) witnesses \(\lambda\in\operatorname{spec}^*(A)\). For each \(f\in F\), use (2) to choose \(b_f\in (P_C)^V\) strictly bounding \(f\restriction C\) pointwise. The number of possible \(b_f\)'s in \(W\) is \(\sigma<\lambda\), and \(\lambda\) is regular. Thus there exists a fixed \(b\in(P_C)^V\) and a subfamily \(F'\in[F]^\lambda\) such that \(b_f=b\) for every \(f\in F'\). No coordinate from \(C\) is unbounded for \(F'\). All unbounded coordinates of \(F'\) are in \(B\subseteq\kappa\), and hence form a bounded subset of the supremum \(\mu\) of \(A\). This contradicts the defining property of the strong spectrum.

Therefore \(\lambda\notin\operatorname{spec}^*(A)\), completing the negative answer to Question 6.4.

**Scope and attribution.** The only large-cardinal inputs are Laver's classical indestructibility theorem and Tsukuura's measurable-cardinal calculation (1); the latter's relevant implication is reproduced explicitly above. The additional construction uses an arbitrarily large Cohen power set at the measurable cardinal together with the chain-condition bound on a cofinal tail. The counterexample is in fact stronger than a separation of the two Tukey spectra: the omitted strong-spectrum cardinal belongs even to the ordinary PCF spectrum. Here \(B\) and hence \(A\) are nonprogressive. No conclusion about the separate progressive Question 6.2, or a progressive-only version of Question 6.4, is claimed. This is a candidate paper proof, not a claim of human peer review or machine verification.


**Independent audit and bounded search.** The exact source theorem and its normal ultrafilter proof, the chain condition, and the pointwise ground-tail bound were independently checked. Targeted searches for Gilton Question 6.4, Tsukuura, and the Cohen construction found no explicit prior answer of this form. No claim of exhaustive priority, Lean validation, or human peer review.


**Strengthening.** [A countable progressive counterexample](ProgressiveStrongSpectrum.md) follows at the same supercompact consistency bound by adding ordinary Prikry forcing and using Tsukuura Theorem 1.3(2). This still does not address Q6.2.
