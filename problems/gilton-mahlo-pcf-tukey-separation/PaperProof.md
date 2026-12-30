# Separating the strong Tukey spectrum from possible cofinalities in a constructible Mahlo model

**Source and scope.** Thomas Gilton, *PCF theory and the Tukey spectrum*, Fundamenta Mathematicae 265 (2024), 15–33, [DOI 10.4064/FM254-1-2024](https://doi.org/10.4064/FM254-1-2024), also [arXiv:2211.13361v1](https://arxiv.org/pdf/2211.13361v1#page=16). Question 6.1 (restating the main Question 1.1) asks whether ZFC proves \(\operatorname{pcf}(A)=\operatorname{spec}(A)\) for every set \(A\) of regular cardinals. Question 6.3 asks whether ZFC proves \(\operatorname{spec}^*(A)\subseteq\operatorname{pcf}(A)\). The relevant definitions are 2.6, 2.8, 2.10, and 5.2. The pair of questions is retained in the official published §6 (PDF p.16). The following one separation answers both questions negatively, relative to the consistency of a Mahlo cardinal. It does not answer the progressive-set Question 6.2.

**Theorem.** Suppose \(V=L\) and \(\kappa\) is a Mahlo cardinal. For every stationary set \(A\subseteq\kappa\) of infinite regular cardinals,
\[
\kappa\in\operatorname{spec}^*(A)\setminus\operatorname{pcf}(A).
\]
In particular, one Mahlo cardinal suffices for the consistency of the simultaneous counterexamples to Questions 6.1 and 6.3. The same conclusion holds in any model where \(\kappa\) is Mahlo and every uniform ultrafilter on \(\kappa\) is regular.

Here Mahlo is used in its usual strongly inaccessible sense, so \(\kappa\) is a regular strong limit and the set of inaccessible cardinals below it is stationary. Only strong inaccessibility and the specified stationary set \(A\) are used in the proof.

## 1. Definitions and the deep input

For any set \(A\) of infinite regular cardinals, write \(P_A=\prod_{a\in A}a\), with pointwise domination. Gilton's definition of possible cofinality applies even to sets which are not progressive:
\[
\operatorname{pcf}(A)=\{\operatorname{cf}(P_A/D):D\text{ is an ultrafilter on }A\}.
\]
For a family \(F\subseteq P_A\), let
\[
\operatorname{ub}(F)=\{a\in A:\{f(a):f\in F\}\text{ is unbounded in }a\}.
\]
A regular cardinal \(\lambda\) belongs to \(\operatorname{spec}(A)\) if some \(F\subseteq P_A\) of size \(\lambda\) satisfies \(\operatorname{ub}(F')\ne\varnothing\) for all \(F'\in[F]^\lambda\). It belongs to \(\operatorname{spec}^*(A)\) if some such family has the stronger property that \(\operatorname{ub}(F')\) is unbounded in \(\sup(A)\) for all \(F'\in[F]^\lambda\). In particular \(\operatorname{spec}^*(A)\subseteq\operatorname{spec}(A)\).

The non-elementary input is H.-D. Donder, *Regularity of ultrafilters and the core model*, Israel Journal of Mathematics 63 (1988), 289–322, [DOI 10.1007/BF02778036](https://doi.org/10.1007/BF02778036). The journal's own [abstract](https://link.springer.com/article/10.1007/BF02778036) explicitly states the theorem we need: in the core model all uniform ultrafilters are regular. In particular this holds in \(V=L\) (the Dodd–Jensen core model of \(L\) is \(L\)). Regularity here is ordinary ultrafilter regularity: for a uniform ultrafilter \(U\) on a set of cardinality \(\kappa\), there is a family \(\langle X_\xi:\xi<\kappa\rangle\) of members of \(U\) such that each point belongs to only finitely many of the \(X_\xi\). This is \((\omega,\kappa)\)-regularity in the convention that the first parameter is the number of sets whose intersection must be empty. We use the **internal core-model** assertion only, not a generic extension version. In particular the weaker consequence sometimes quoted for universes without inner measurables, \((\omega,\lambda)\)-regularity for every \(\lambda<\kappa\), is not being substituted for the full regularity conclusion. We also do not assume that all ultrafilters in an arbitrary ambient universe are regular.

## 2. The strong-spectrum inclusion

This is a strengthening of the witness of Gilton's Proposition 4.1. For each \(\xi<\kappa\), define \(f_\xi\in P_A\) by
\[
f_\xi(a)=\begin{cases}\xi,&\xi<a,\\0,&a\leq\xi.\end{cases}
\]
The functions are pairwise distinct: if \(\xi\ne\eta\), evaluate them at any \(a\in A\) above \(\max\{\xi,\eta\}\), which exists by stationarity. Thus \(F=\{f_\xi:\xi<\kappa\}\) has size \(\kappa\).

Let \(F'\subseteq F\) have cardinality \(\kappa\), and put \(I=\{\xi<\kappa:f_\xi\in F'\}\). Regularity of \(\kappa\) implies that \(I\) is unbounded in \(\kappa\). Its set of limit points
\[
C_I=\{a<\kappa:\sup(I\cap a)=a\text{ and }a>0\}
\]
contains a club (indeed is a club with the usual nonzero limit-point convention). Stationarity of \(A\) implies that \(A\cap C_I\) is stationary and hence unbounded in \(\kappa\). For each \(a\in A\cap C_I\), the values \(\{f_\xi(a):\xi\in I\cap a\}=I\cap a\) are unbounded in \(a\). Consequently \(A\cap C_I\subseteq\operatorname{ub}(F')\). In particular \(\operatorname{ub}(F')\) is unbounded in \(\kappa=\sup(A)\), proving \(\kappa\in\operatorname{spec}^*(A)\).

## 3. No reduced product has cofinality \(\kappa\)

Fix any ultrafilter \(D\) on \(A\). There are two exhaustive cases.

**Case 1: \(D\) is not uniform.** There is \(B\in D\) with \(|B|<|A|=\kappa\). Since \(\kappa\) is regular, \(B\) is bounded in \(\kappa\). Fix an infinite cardinal \(\rho<\kappa\) which bounds both \(|B|\) and all the cardinals in \(B\). Since \(\kappa\) is a strong limit,
\[
|P_B|\leq\rho^{|B|}\leq\rho^\rho=2^\rho<\kappa.
\]
Restriction to \(B\) induces an order isomorphism between \(P_A/D\) and \(P_B/(D\restriction B)\): comparison is unchanged when restricted to the measure-one set \(B\), and any function on \(B\) extends by zero on \(A\setminus B\). Therefore \(\operatorname{cf}(P_A/D)<\kappa\).

**Case 2: \(D\) is uniform.** Transfer \(D\) along any bijection \(\kappa\to A\) to a uniform ultrafilter on \(\kappa\). By Donder's theorem it is regular, so transferring the family back yields \(X_\xi\in D\) for \(\xi<\kappa\) such that the set \(s(a)=\{\xi<\kappa:a\in X_\xi\}\) is finite for every \(a\in A\).

Consider **any** sequence \(\langle h_\xi:\xi<\kappa\rangle\subseteq P_A\), allowing repetitions. Set
\[
g(a)=\begin{cases}0,&s(a)=\varnothing,\\
\max\{h_\xi(a):\xi\in s(a)\}+1,&s(a)\ne\varnothing.
\end{cases}
\]
Since each \(a\) is an infinite cardinal, hence a limit ordinal, the successor of a finite maximum of ordinals below \(a\) is still below \(a\). Thus \(g\in P_A\). For every \(\xi<\kappa\), \(h_\xi(a)<g(a)\) on \(X_\xi\in D\), so \([h_\xi]_D<[g]_D\). Every family of at most \(\kappa\) classes in the reduced product is consequently strictly bounded above (choose representatives and pad the sequence). In particular it is not cofinal, and \(\operatorname{cf}(P_A/D)>\kappa\).

These cases give \(\kappa\notin\operatorname{pcf}(A)\). Together with §2 this proves the theorem. No assumption of progressiveness of \(A\), scale existence for the bounded ideal, normality or countable completeness of \(D\), or preservation of regularity in a forcing extension is made.

## 4. Consistency and limitations

Given a Mahlo cardinal in a universe satisfying ZFC, the same ordinal is Mahlo in its constructible inner model: regularity and the strong-limit property hold downward, and every club in \(\kappa\) belonging to the inner model is a club in the outer universe. The outer inaccessible cardinals below \(\kappa\) remain inaccessible in \(L\); hence they meet each such club. Work internally in \(L\), where all the hypotheses of the theorem hold with, for example, the stationary set of inaccessible cardinals below \(\kappa\). This is a formal relative consistency proof from ZFC plus a Mahlo cardinal, not an appeal to an externally countable transitive model.

Thus \(\operatorname{pcf}(A)\subseteq\operatorname{spec}(A)\), Gilton Lemma 2.12, can be a strict inclusion, and even the stronger spectrum can contain a regular cardinal outside \(\operatorname{pcf}(A)\). The construction differs from the discussion near Gilton Lemma 4.4, which sought an appropriate forcing with \(A\) nonstationary. Here the input about regular ultrafilters permits a **stationary** choice in the core model and no forcing is required. Gilton's Theorem 3.5 and its consequence already provide a model of equality for all \(A\), relative to ZFC. Combined with this result, the positive universal assertion is independent provided the Mahlo hypothesis is consistent. We have not established the least possible consistency strength of a separation.

The example has \(|A|=\kappa\), so is not progressive. It gives no decision of Q6.2, the distinct progressive version. Nor does it settle Question 6.4, 6.5, 6.6 or 6.7. In particular \(\kappa\) is a limit point of \(A\subseteq\operatorname{pcf}(A)\), so it is not a counterexample to the weaker inclusion asked in Question 6.5.

**Attribution.** The original stationary witness is Gilton Proposition 4.1; the extension to the strong spectrum follows because the stationary set intersects the club of limit points in an unbounded set, not just in one point. The core-model input is the published 1988 regularity theorem of Donder. The argument combines these with the point-finite diagonal upper bound in §3. This manuscript is a candidate paper proof, not a claim of human peer review or machine verification.


**Audit and bounded literature check (2026-12-30).** Independent reader verified the exact definitions, both numbered questions, unrestricted domain, and the use of Donder's internal core-model regularity theorem. Searches for the title, question numbers, Mahlo/Donder combination and related papers, including Benhamou arXiv:2603.00305 and four Hexagon queries, found no explicit prior answer to this separation. This is a limited search, not a global priority assertion. No Lean or human peer review.


**Separate question.** [Q6.4](StrongSpectrumAboveSupremum.md) is answered by a different construction from one supercompact, in which a possible cofinality above the supremum does not belong to the strong spectrum.


**Literature note.** Gilton Q6.7 has an independent published answer by Assaf Rinot, *May the successor of a singular cardinal be Jónsson?*, [DOI 10.1007/s40574-025-00525-z](https://doi.org/10.1007/s40574-025-00525-z), Proposition 2.6. It is not part of our new answers.


**Strengthening / updated scope.** [SuslinStrongSpectrum.md](SuslinStrongSpectrum.md) proves a ZFC tail-surjective strong-spectrum witness from any κ-Souslin tree, lowers the consistency upper bound for the specified regular-limit nonstationary separation to one inaccessible (exact equiconsistency for this configuration), and gives a scoped Q6.6 characterization in L and preservation under κ-Knaster forcing. Q6.6 in arbitrary models remains open; Q6.1/Q6.3 still count as the same mathematical contribution. Combined strengthened rating 3.44/5 (previous 3.20).
