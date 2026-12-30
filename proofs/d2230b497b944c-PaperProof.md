# A diamond for the old ground without a diamond at an inaccessible cardinal

**Candidate paper proof:** affirmative answer to Garti–Shelah, *Double weakness*, Acta Mathematica Hungarica **163** (2021), 379–391, Question 1.6 on p. 381. [DOI 10.1007/s10474-021-01132-y](https://doi.org/10.1007/s10474-021-01132-y); [published author copy](https://shelah.logic.at/files/205739/Garti-Shelah2021_Article_DoubleWeakness%20(2).pdf).

The argument combines a published large-cardinal preparation of Benhamou–Zhang with the Radin stationary-set analysis of Ben-Neria and Woodin's theorem. The new step is to use enumeration functions from the ground **before** the continuum-increasing preparation, not enumerations from the immediate Radin ground.

## 1. The question and theorem

Garti and Shelah ask for a forcing extension of a ground universe in which an inaccessible cardinal fails the full diamond principle but a particular candidate sequence cannot be refuted by a subset belonging to the ground.

For transitive \(V\subseteq W\) with the same ordinals and \(\kappa\) regular in \(W\), write \(V\)-\(\Diamond_\kappa\) if there is a sequence \(\langle S_\alpha\subseteq\alpha:\alpha<\kappa\rangle\) in \(W\) for which, for every \(A\in\mathcal P(\kappa)^V\),
\[
W\models\{\alpha<\kappa:S_\alpha=A\cap\alpha\}\text{ is stationary in }\kappa.
\]
Unlike \(\Diamond_\kappa\) in \(W\), this only demands guessing the subsets belonging to \(V\). The requested configuration is therefore
\[
W\models\kappa\text{ is strongly inaccessible and }\neg\Diamond_\kappa,
\qquad V\text{-}\Diamond_\kappa\text{ holds in }W.
\]

**Theorem.** Relative to the existence, with GCH, of an \(H(\lambda^{++})\)-hypermeasurable cardinal \(\kappa<\lambda\) where \(\lambda\) is the least measurable cardinal above \(\kappa\), there exist a ground universe \(V_0\) and its set-forcing extension \(W\) satisfying this configuration. In particular, the answer to Question 1.6 is affirmative.

We use exactly the hypermeasurability convention of Benhamou–Zhang's *Transferring compactness*: an elementary embedding of the universe with critical point \(\kappa\), retaining \(H(\lambda^{++})\) and the stipulated \(\kappa\)-closure. The stated consistency assumption is a sufficient upper bound; no claim of optimality is made.

## 2. The preparatory extension and its actual lift

Apply the preparation of Benhamou–Zhang, *Transferring compactness*, Journal of the London Mathematical Society **109** (2024), e12940, [DOI 10.1112/jlms.12940](https://doi.org/10.1112/jlms.12940), Sections 4.1–4.2 and Proposition 4.3. The same preparation occurs as Sections 3.1–3.2 and Proposition 3.3 in [arXiv:2307.06910v3](https://arxiv.org/abs/2307.06910v3).

Their first step gives a universe \(V_0\) in which GCH holds at inaccessible cardinals \(\alpha\leq\kappa\), and an embedding
\[
j_0:V_0\longrightarrow M_0,\qquad
\operatorname{crit}(j_0)=\kappa,\qquad
H(\lambda^{++})^{V_0}\subseteq M_0.
\]
This \(V_0\), after the first step of their preparation, is our ground universe for Question 1.6.

Their second step is a set forcing \(\mathbb P_{\kappa+1}\in V_0\) with the \(\kappa^+\)-chain condition. In \(V_1=V_0[G]\), their Proposition 4.3 constructs an actual lifted elementary embedding
\[
j_1:V_1\longrightarrow M_1,\qquad
j_1\restriction V_0=j_0,\qquad
H(\lambda^{++})^{V_1}\subseteq M_1
\]
and establishes \(2^\kappa=2^\lambda=\lambda^+\) in \(V_1\). The critical point stays \(\kappa\). In particular, \(\kappa\) is inaccessible, and the \(\kappa^+\)-chain condition preserves \(\kappa^+\) from \(V_0\) to \(V_1\). The target \(M_0\) computes \(\mathcal P(\kappa)^{V_0}\) and \((\kappa^+)^{V_0}\) correctly because it is an inner model of \(V_0\) containing \(H(\lambda^{++})^{V_0}\). Similarly the displayed hereditary-size agreement applies in \(M_1\) to the new subsets and successor cardinals of \(V_1\).

The **lift identity** \(j_1\restriction V_0=j_0\) is essential. Merely knowing that there exists some large-cardinal embedding in the second extension would not establish the identity of the old enumeration below.

## 3. The Radin extension

In \(V_1\), use the derived measure sequence \(\bar W\) of length \(\lambda\) built from \(j_1\) in Benhamou–Zhang (2024), Section 5, introductory paragraphs (arXiv v3, Section 4, introductory paragraphs). Their hereditary-size agreement is exactly the hypothesis used for that construction; the good-measure-sequence property is established there by the usual reflection to internal constructing embeddings. We take its initial segment
\[
\bar U=\bar W\restriction\kappa^+,
\qquad \operatorname{lh}(\bar U)=\kappa^+,
\]
using the convention that the length counts the number of ultrafilter entries, separately from the initial critical point. A prefix of a good measure sequence is good: its measures are the same initial measures, and each of these concentrates on the same class of good sequences. All the proper prefixes used here already belong to \(M_1\). Concretely, their hereditary sizes are at most \(2^\kappa=\lambda^+\), below \(\lambda^{++}\), as the measures are subsets of \(\mathcal P(V_\kappa^{V_1})\) and there are fewer than \(\kappa^+\) entries. For each \(\tau<\kappa^+\) and \(Z\subseteq V_\kappa^{V_1}\) in \(V_1\), the defining relation is
\[
Z\in U(\tau)\quad\Longleftrightarrow\quad
\bar U\restriction\tau\in j_1(Z).
\]

Let \(K\subseteq R_{\bar U}\) be standard Radin-generic over \(V_1\), and put \(W=V_1[K]\). Since
\[
\kappa^+=\operatorname{cf}(\operatorname{lh}(\bar U))
\leq\operatorname{lh}(\bar U)=\kappa^+<2^\kappa
\]
in the immediate Radin ground \(V_1\), the standard regularity/inaccessibility theorem for Radin forcing and Woodin's diamond-killing theorem imply
\[
W\models\kappa\text{ is strongly inaccessible and }\neg\Diamond_\kappa.
\]
The exact two implications in this length range are collected in Benhamou–Zhang (2024), Introduction, items (2) and (4); see also Ben-Neria–Zhang, *Compactness and guessing principles in the Radin extensions*, [arXiv:2105.01037](https://arxiv.org/abs/2105.01037), Theorem 4.5 (Woodin).

Write \(\mathcal{MS}\) for the class of measure sequences in the immediate ground \(V_1\), and \(\mathcal{MS}_K\) for the set of lower measure sequences appearing in the stems of the generic filter \(K\), not the fixed top sequence \(\bar U\). For a measure sequence \(w\), denote its critical cardinal by \(\kappa(w)\), and set \(O(Z)=\{\kappa(w):w\in Z\}\). We use the following exact stationary-set fact.

**Radin positivity fact (Ben-Neria).** If \(\operatorname{cf}(\operatorname{lh}(\bar U))\geq\kappa^+\) and \(Z\in V_1\), \(Z\subseteq\mathcal{MS}\cap V_\kappa^{V_1}\), is in \(U(\tau)\) for unboundedly many \(\tau<\operatorname{lh}(\bar U)\), then \(O(Z\cap\mathcal{MS}_K)\) is stationary in \(\kappa\) in \(V_1[K]\).

This is the consequence of Ben-Neria's Proposition 15 explicitly stated after Theorem 3.15 in Benhamou–Zhang, arXiv v3, p. 21. The crucial conclusion concerns the actual *generic* measure sequences, not only the ground set of their possible critical points. In each generic filter at most one lower measure sequence has a given critical point, since stems have strictly increasing critical points and stronger conditions retain both the critical points and the associated sequences of their weaker conditions. Consequently all the definitions by a generic measure point below are unambiguous.

## 4. An explicit sequence guessing every subset in the original ground

The essential construction is carried out with enumeration functions from \(V_0\), rather than from \(V_1\).

In \(V_0\), choose, for every inaccessible cardinal \(\alpha<\kappa\), a function
\[
e_\alpha:(\alpha^+)^{V_0}\longrightarrow\mathcal P(\alpha)^{V_0}
\]
that is onto and has cofinal fibers. Such functions exist by GCH at these \(\alpha\): take a bijection from \(\alpha^+\) onto \(\mathcal P(\alpha)\), and compose with any surjection of \(\alpha^+\) to itself whose fibers are cofinal (for example, use a partition of this infinite regular cardinal into \(\alpha^+\) disjoint unbounded sets). Let \(e\) be the function collecting the \(e_\alpha\)'s, with domain exactly the inaccessible cardinals less than \(\kappa\). Thus \(e\in V_0\).

By elementarity of \(j_0\) and the agreement of \(M_0\) with \(V_0\) at \(\mathcal P(\kappa)\) and \(\kappa^+\), the function
\[
e_*:=j_0(e)(\kappa)
\]
is an enumeration of \(\mathcal P(\kappa)^{V_0}\), indexed by the original \(\kappa^+\), with every value occurring on a cofinal set of indices. In particular, \(\kappa\) is in the domain of \(j_0(e)\): it is strongly inaccessible in \(M_0\) and less than \(j_0(\kappa)\).

The lift identity now implies, as an equality of actual functions on ordinals,
\[
j_1(e)(\kappa)=j_0(e)(\kappa)=e_*.
\]
This continues to enumerate the original subsets, not the enlarged \(\mathcal P(\kappa)^{V_1}\).

For a possible lower measure sequence \(w\in\mathcal{MS}\cap V_\kappa^{V_1}\), define in \(V_1\)
\[
s(w)=
\begin{cases}
e_{\kappa(w)}(\operatorname{lh}(w)),&
\kappa(w)\in\operatorname{dom}(e)
\ \text{and}\ \operatorname{lh}(w)\in\operatorname{dom}(e_{\kappa(w)}),\\
\varnothing,&\text{otherwise}.
\end{cases}
\]
In particular \(s(w)\subseteq \kappa(w)\). One can equivalently take the same definition on all finite or transfinite sequences of the Radin shape with critical coordinates below \(\kappa\), so its defining test is absolute at good measure sequences. This convention also treats the ordinary ordinal points of a Radin stem.

In \(W\) define the desired single sequence by
\[
S_\alpha=
\begin{cases}
s(w),&w\in\mathcal{MS}_K\text{ and }\kappa(w)=\alpha,\\
\varnothing,&\text{no such }w\text{ exists}.
\end{cases}
\]
This definition uses only the fixed function \(e\) and the actual generic lower measure sequence; it does not depend on the set to be guessed.

Fix an arbitrary \(A\subseteq\kappa\) in \(V_0\). Work temporarily in \(V_1\), and let
\[
Z_A=\{w\in\mathcal{MS}\cap V_\kappa^{V_1}:
      s(w)=A\cap\kappa(w)\}.
\]
The set exists in \(V_1\) because \(A,e\) both belong to \(V_0\) and thus to \(V_1\); the standard class of good measure sequences is restricted here to a set.

Since \(e_*\) lists the original subsets with cofinal repetitions, the following set of indices is unbounded in \(\kappa^+\):
\[
T_A=\{\tau<\kappa^+:e_*(\tau)=A\}.
\]
For every \(\tau\in T_A\), use the definition of \(U(\tau)\) and evaluate the transformed definition of \(Z_A\) at its seed \(\bar U\restriction\tau\). This good seed, in \(M_1\), has critical point \(\kappa\) and length \(\tau\). By the preceding computation,
\[
j_1(s)(\bar U\restriction\tau)
=j_1(e)(\kappa)(\tau)
=e_*(\tau)=A.
\]
As \(j_1(A)\cap\kappa=A\), it follows that
\[
\bar U\restriction\tau\in j_1(Z_A)
\quad\text{and hence}\quad
Z_A\in U(\tau).
\]
The usual internal recognition of the reflected proper measure-sequence prefixes is furnished by the good derived-sequence construction in Section 5 of Benhamou–Zhang; equivalently one can intersect the definition's domain with its common measure-one set of good sequences. The evaluation of the old function \(e\) at the seed is unaffected.

We have shown \(Z_A\) to be \(\bar U\)-positive. The Radin positivity fact therefore gives
\[
W\models O(Z_A\cap\mathcal{MS}_K)\text{ is stationary in }\kappa.
\]
For every \(\alpha\) in this stationary set the defining generic measure point satisfies
\[
S_\alpha=s(w)=A\cap\alpha.
\]
The set \(\{\alpha<\kappa:S_\alpha=A\cap\alpha\}\) is consequently stationary in \(W\).

The argument works for every \(A\in\mathcal P(\kappa)^{V_0}\), so this single sequence witnesses \(V_0\)-\(\Diamond_\kappa\) in \(W\). Section 3 has already proved \(\neg\Diamond_\kappa\) in \(W\). Thus this sequence must miss some subset of \(\kappa\) in \(W\), but no subset of the original ground \(V_0\) witnesses that failure. The extension \(V_0\subseteq V_1\subseteq W\) is a set-forcing extension, as required. This proves the theorem.

## 5. Comparison, checks, and exact scope

1. The mechanism for the positive guessing assertion is adapted from Cummings–Magidor's measure-length enumeration argument, as reproduced by Ben-Neria–Zhang, *Compactness and guessing principles in the Radin extensions*, Observation 4.3 and Theorem 4.4. There the enumeration is chosen in the **immediate** Radin ground and all its subsets of \(\kappa\) have to be guessed; its size is the new power set. Here the enumeration is retained from \(V_0\), and the lift makes the relevant target list the old power set of size \(\kappa^+\), strictly less than the current \(2^\kappa\). The two inequalities are exactly what allow the relative diamond and the failure of full diamond to coexist.

2. The pertinent literature also establishes that for a Radin forcing which preserves the regularity of \(\kappa\), diamond relative to the **immediate** Radin ground is equivalent to full diamond; see Ben-Neria–Zhang, Theorem 4.2 and Observation 4.3, reproducing Cummings–Magidor. Thus our argument deliberately does **not** assert \(V_1\)-\(\Diamond_\kappa\). The original ground in Question 1.6 is instead \(V_0\), with the entire second preparation followed by Radin forcing as the extension. This is a genuine set-forcing ground–extension pair, not a change of the quantifier in the question. In fact Woodin's argument supplies a missed subset already in \(V_1\setminus V_0\); such a subset is new over the ground \(V_0\).

3. No claim is made about preserving the large-cardinal status of \(\kappa\) above inaccessibility, the weak diamond, or the optimal large-cardinal hypothesis.

4. Public indexed searches for the exact title and question, for the ground-relative diamond failure question, and for the same terms on WRS and Hexagon did not identify an exact previous answer; repository searches for the source and result likewise produced no overlapping entry. This is not an exhaustive priority claim. Live comprehensive WRS and Hexagon access was unavailable. The result uses the cited published theorems, not replacements for those theorems.

## References

- S. Garti and S. Shelah, *Double weakness*, Acta Math. Hungar. 163 (2021), 379–391. [DOI 10.1007/s10474-021-01132-y](https://doi.org/10.1007/s10474-021-01132-y). Question 1.6, p. 381; Section 3, Woodin's proof and its immediate-ground limitation.
- T. Benhamou and J. Zhang, *Transferring compactness*, J. London Math. Soc. 109 (2024), e12940. [DOI 10.1112/jlms.12940](https://doi.org/10.1112/jlms.12940). Sections 4.1–4.2, Proposition 4.3, Section 5 opening for the derived good measure sequence; Introduction items (2) and (4) for the Radin cardinal and diamond theorems. [arXiv:2307.06910v3](https://arxiv.org/abs/2307.06910v3), corresponding Sections 3.1–3.2 and Proposition 3.3, Theorem 3.15 and the paragraph following it (p. 21), Section 4 opening.
- O. Ben-Neria, *Diamonds, compactness, and measure sequences*, J. Math. Log. 19 (2019), 1950002. [DOI 10.1142/S0219061319500028](https://doi.org/10.1142/S0219061319500028), Proposition 15. The positivity theorem's interpretation on actual generic points is explicit in the preceding Benhamou–Zhang source.
- O. Ben-Neria and J. Zhang, *Compactness and guessing principles in the Radin extensions*, [arXiv:2105.01037](https://arxiv.org/abs/2105.01037), Definition 4.1, Theorem 4.2 (Cummings–Magidor), Observation 4.3, Theorem 4.4 and Theorem 4.5 (Woodin); this is the relevant earlier measure-length guessing technique.
- J. Cummings, S. D. Friedman and M. Golshani, *Collapsing the cardinals of HOD*, [arXiv:1601.03482](https://arxiv.org/abs/1601.03482), Section 2.2, Definitions 2.5–2.9, for standard Radin measure sequences, their good-sequence property, and the increasing generic sequence.

AI-assisted paper proof. Not a Lean formalization or a peer-reviewed publication.
