# A limit-intersection obstruction for literal descending forcing suborders

**Status:** technical diagnostic, not a solution of the transfinite Question 32. The finite leapfrogging construction is separate and does not rely on the limit-intersection assertion discussed here.

The relevant distinction is between intersection of the **posets as suborders** and intersection of their Boolean completions as complete subalgebras. In a full-support product these need not give the same forcing. This distinction is already important for countably closed set forcing.

## 1. A self-contained counterexample to the literal suborder version

Work over \(V\models\mathrm{ZFC}\). Set
\[
 Q=\operatorname{Add}(\omega_1,1),\qquad
 P=\prod_{n<\omega}Q
\]
with full support. Here \(Q\) is the poset of countable partial binary functions on \(\omega_1\). Embed the tail products
\[
 P_m=\{p\in P:\forall n<m\ (p(n)=1_Q)\}
\]
by putting top conditions at the omitted coordinates, and put \(P_\omega=\{1_P\}\).

All \(P_m\) are complete suborders (the coordinate restriction is a projection), \(P\) is \(<\omega_1\)-closed, and
\[
 P_\omega=\bigcap_{m<\omega}P_m
\]
as literal subsets of \(P\). If \(G\) is \(P\)-generic and \(G_m=G\cap P_m\), then nevertheless
\[
 V\subsetneq\bigcap_{m<\omega}V[G_m].
 \tag{1}
\]

**Proof.** Write \(g_n:\omega_1\to2\) for the coordinate generic functions. Countable closure guarantees that for every \(\alpha<\omega_1\) the vector \(v_\alpha=(g_n(\alpha):n<\omega)\) belongs to \(V\). Let \(E_0\) mean eventual equality of binary sequences, and define in the full extension
\[
 f:\omega_1\longrightarrow (2^\omega/E_0)^V,\qquad
 f(\alpha)=[v_\alpha]_{E_0}.
\]
In particular the equivalence classes here are the old classes: there are no new reals. Each tail extension \(V[G_m]\) can compute \(f\) by replacing the first \(m\) bits by zeros. This gives the same class modulo finite change, and the codomain \((2^\omega/E_0)^V\) can be used as a ground parameter. Thus \(f\in V[G_m]\) for every \(m\).

But \(f\notin V\). For any condition \(p\in P\), the union of its countable coordinate domains is countable. Choose \(\alpha\) outside that union. There are extensions \(p_0,p_1\) of \(p\) setting every \(g_n(\alpha)\) respectively to zero and to one. They force different values of \(f(\alpha)\), because the two constant sequences are not eventually equal. Hence no condition can force \(f\) equal to any specified ground function. This proves (1). To obtain a set of ordinals rather than a function to an arbitrary ground set, use a fixed ground well-order of \((2^\omega/E_0)^V\) and code the graph of the resulting ordinal-valued function by ordinal pairing. \(\square\)

This shows exactly where the Boolean algebra assumption enters. Let \(B=\operatorname{RO}(P)\) and let \(B_m\) be the corresponding complete subalgebra from \(P_m\). For any fixed \(\alpha<\omega_1\), consider the Boolean value
\[
 d=\|\forall^\infty n\; g_n(\alpha)=0\|_B .
\]
It lies in every \(B_m\) because deleting finitely many coordinates does not change the assertion. It is neither \(0\) nor \(1\), as witnessed by the conditions specifying all zeros and all ones at \(\alpha\). Therefore
\[
 \operatorname{RO}(P_\omega)=\{0,1\}
 \quad\text{while}\quad
 \bigcap_{m<\omega}B_m\supsetneq\{0,1\}.
 \tag{2}
\]
There is no contradiction to the genuine Jech Boolean algebra result, whose terminal algebra is the *intersection of the complete Boolean subalgebras*.

## 2. Relevance to the hypothesis of Reitz–Williams Lemma 15

The source is J. Reitz and K. J. Williams, *Inner mantles and iterated HOD*, [arXiv:1810.08702v2, pp.9–10](https://arxiv.org/pdf/1810.08702v2#page=9), [DOI:10.1002/malq.201800071](https://doi.org/10.1002/malq.201800071). Lemma 14 uses actual complete Boolean subalgebras. Lemma 15 then formulates a class-forcing version in terms of a continuous descending class sequence of complete suborders and compatible progressively distributive set-head factorizations.

Taken with continuity meaning only literal intersection of the suborders, the hypotheses of that version are insufficient even in the set-sized case: use \(P,P_m,P_\omega\) above and \(i=\omega\). The forcing is \(<i^+\)-closed and pretame. Regard it as a class forcing with no nontrivial coordinates past its set length; for each arbitrarily large \(\kappa\) use \(Q_\kappa=P\) and the trivial tail. Its intersections with the \(P_m\) are \(P_m\) themselves, complete suborders in the stipulated continuous sequence, coded by a single set (hence class). The conclusion would contradict (1).

The qualification about the meaning of continuity matters. If the intended hypothesis instead requires continuity of the complete Boolean subalgebras at each bounded head, this example violates that stronger hypothesis by (2). With that stronger interpretation nothing here contradicts the Boolean-algebra intersection theorem. In particular, one should verify that strengthened condition, or supply a different limit argument, before using a coordinate-deletion sequence.

## 3. A corresponding obstruction in the first \(\omega\) coordinates of the source's row construction

The same phenomenon is not restricted to equal coordinate sizes. Let \(r_n\) be arbitrary countably many uncountable regular cardinals, and take the full-support product of Cohen forcings each of which has a generic binary column \(g_n:r_n\to2\), for instance \(\operatorname{Add}(r_n,\lambda_n)\) with \(\lambda_n>0\) and the first column selected. Define the ground set
\[
 D=\left(\prod_{n<\omega}r_n\right)^V,
 \qquad F:D\longrightarrow(2^\omega/E_0)^V,
 \qquad F(t)=[(g_n(t(n)))_{n<\omega}]_{E_0}.
\]
The product is countably closed, so the displayed vectors and classes are ground reals and ground equivalence classes. Each tail extension can again compute \(F\) by finite zero padding. Given any condition in the full product choose, in \(V\), \(t(n)<r_n\) outside the domain of that condition's selected binary column in coordinate \(n\). This is possible at every coordinate, since conditions have domain of size \(<r_n\). The two extensions fixing all these bits to zero or to one show that no condition decides \(F\) as a ground function. Thus \(F\) belongs to every tail model, but not to \(V\), irrespective of how rapidly the \(r_n\) increase.

Compare this with the literal Definition 5 of \(\mathbb M(\eta)\) in the cited arXiv version. Take \(\eta=\omega\). The first \(\omega\) coding points in its enumeration have row indices \(n\), in strictly increasing order. At the \(n\)-th such point, there are no earlier points of higher row index, so the dependency subforcing is trivial. The bounded initial segment on these points is exactly a full-support product of ground lottery sums. A condition may select every positive Cohen summand \(\operatorname{Add}(r_n,(2^{<r_n})^{++})\) on this bounded segment. Below that condition the preceding paragraph applies to this initial-segment generic, which is generic by the ordinary iteration restriction projection.

The specific row submodel \(V[G_m]\) in Claim 13 of the source contains the first \(\omega\)-segment coordinate generics with row index at least \(m\), by its restriction to those coordinates (their dependencies remain trivial). It therefore contains \(F\), using the same ground \(D\) and finite padding. The full extension still has \(F\notin V\), since \(F\) was already new in the bounded initial-segment extension. Yet the subforcing retaining rows of index \(\ge\omega\) is literally trivial. Thus the equality of this coordinate-tail intersection with \(V[G_\omega]=V\) does not hold in this cone, regardless of the correctness of any actual mantle or HOD identification at successor steps.

This observation only concerns the explicit forcing and its tail submodels as specified in the public arXiv version. It is not a claim that no alternative class-forcing construction can establish the authors' main existence assertions, nor is it a negative answer to transfinite Question 32. In particular, the finite leapfrogging construction needs no such limit equality.

## 4. Context and priority

Descending intersections of complete Boolean subalgebras, rather than literal poset intersections, have long been studied by Jech, Grigorieff, Sakarovitch and Zadrożny. The [2022 discussion by Ur Ya'ar](https://mathoverflow.net/questions/424902/understanding-descending-intersections-of-generic-extensions) explicitly distinguishes direct limits from full-support products and describes the reduced-product forcing at the limit. Thus the general underlying phenomenon is classical. The contribution of this note is the explicit elementary counterexample and its relevance to the concrete suborder hypothesis and source row construction; it is a diagnostic, not a newly solved open question. No priority claim is made about the counterexample.

**Independent review (28 December 2026).** Verified the actual text of arXiv v2 Lemmas 14–15 and Definition 5, including the distinction between literal suborders and complete Boolean subalgebras. In the full-support countable product, countable closure keeps each binary vector in the ground model, while a free coordinate choice across all factors forces distinct eventual-equality classes, so the common function really is new. The increasing-coordinate example applies to the initial ω root coordinates with trivial dependencies. This is a precise limit-step diagnostic of the public arXiv formulation, not a claim about every statement of the published article, nor a counterexample to the finite result or to the possibility of another transfinite construction. The classical reduced-product precedent is credited, and this note is not counted as solving an additional open question.
