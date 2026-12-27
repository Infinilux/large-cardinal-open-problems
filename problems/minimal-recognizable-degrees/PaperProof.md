# Independence of nonzero minimal recognizable degrees

**Status.** Candidate paper answer, with standard forcing ingredients credited; no claim of a new forcing technique or Lean verification.

## 1. Source and scope

M. Carl, P. Schlicht and P. Welch, *Recognizable sets and Woodin cardinals: computation beyond the constructible universe*, Annals of Pure and Applied Logic 169 (2018), 312–332, [DOI:10.1016/j.apal.2017.12.007](https://doi.org/10.1016/j.apal.2017.12.007), [accepted manuscript, Q5.5, p.20](https://research-information.bris.ac.uk/ws/portalfiles/portal/139035019/Recognizable_sets_and_Woodin_cardinals_20171203_.pdf#page=21), ask whether there is a minimal degree for their recognizable-closure reducibility.

Definitions 2.2 and 2.6 allow finite ordinal parameters in OTM recognizability and finite chains of relative recognizability. Write \(\mathcal C^V(y)\) for this closure of a set of ordinals \(y\) as computed in the ambient universe \(V\); \(x\leq_{\mathrm{rec}}y\) means \(x\in\mathcal C^V(y)\). The superscript \(V\) is essential, as recognizability need not be preserved between forcing extensions. As in the cited discussion of minimal \(\Delta^1_2\)-degrees, “minimal” is understood in the nontrivial sense of a degree strictly above the least degree, with no degree strictly between. The least degree itself always exists.

**Theorem.** Relative to the consistency of ZFC, both existence and nonexistence of a nonzero minimal recognizable degree are consistent, even with the additional requirement that \(\mathcal C^V(\varnothing)\) is strictly smaller than the universe of sets of ordinals. More precisely:

* In a one-real Sacks extension \(V=L[s]\), for every set of ordinals \(y\),
  \[
  \mathcal C^V(y)=L[y]\cap\mathcal P(\mathrm{Ord}),
  \]
  where the right hand side denotes the class of all sets of ordinals in \(L[y]\). There are exactly two recognizable degrees, so the nonzero one represented by \(s\) is minimal.
* In a one-real Cohen extension \(V=L[c]\) the same equation holds for every \(y\), but there are no nonzero minimal degrees.

Both conclusions concern the full domain of sets of ordinals, not just reals. In particular they also apply to the restriction of the degrees to reals.

## 2. Recognizability and homogeneous extensions

We use the source's Lemma 2.1(2) (accepted manuscript p.5), the relativized Koepke–Dawson theorem: a set of ordinals \(x\) is OTM-computable from an oracle \(y\) with an ordinal parameter if and only if \(x\in L[y]\). In particular, taking a large enough ordinal bound on the candidate and oracle and comparing each bit gives a recognizing program. Thus
\[
L[y]\cap\mathcal P(\mathrm{Ord})\subseteq\mathcal C^V(y).
\tag{1}
\]
There is no restriction to reals in Lemma 2.1(2); the finite tuple of ordinal parameters can be encoded by one ordinal, as in Definition 2.2.

Conversely, any set of ordinals recognizable relative to \(y\) is ordinal-definable in \(V\) from \(y\) and finitely many ordinals. Indeed the unique set of ordinals below the specified bound accepted by a specified OTM program is definable by the first-order predicate for an accepting computation. Lemma 2.3 of the source gives an equivalent first-order description via \(L[y,x]\). For a finite chain as in Definition 2.6, substitute the unique definitions of the intermediate oracles successively. Therefore
\[
\mathcal C^V(y)\subseteq\mathrm{OD}^V(y)\cap\mathcal P(\mathrm{Ord}),
\tag{2}
\]
where \(\mathrm{OD}^V(y)\) means ordinal-definability in \(V\) with the additional parameter \(y\).

Suppose \(W\subseteq V\) is a transitive ground with all ordinals, \(y\in W\), and \(V\) is a forcing extension of \(W\) by a weakly homogeneous or cone-homogeneous forcing. A sentence with only ground-model parameters is decided by the top of the forcing: otherwise two cones forcing opposite statements could be mapped to compatible conditions, or in the cone-homogeneous case to isomorphic cones. Check-name parameters are unchanged by the corresponding identifications. Consequently, any set \(x\subseteq\mu\) uniquely defined in \(V\) from \(y\) and ordinal parameters already belongs to \(W\). The top decides every instance of the defining membership predicate, and the forcing relation in \(W\) yields \(x\) by Separation on \(\mu\). This is the usual homogeneous-forcing argument for ordinal-definable sets; for recognizability see also source Lemma 3.15.

Taking \(W=L[y]\), (1)–(2) imply the desired equality whenever \(V=L[y]\) or \(V\) is a weakly or cone-homogeneous forcing extension of \(L[y]\).

## 3. Sacks minimality

Work over \(L\), with the usual Sacks forcing of perfect trees on \(2^{<\omega}\), ordered by inclusion. It is cone-homogeneous: for any perfect tree \(T\), a homeomorphism \(2^\omega\to[T]\) coded in \(L\) induces an order isomorphism between the total Sacks forcing and its cone below \(T\), by mapping perfect closed subsets. Hence no new ordinal-definable sets of ordinals appear in \(L[s]\).

For completeness, the familiar minimality proof works for sets of arbitrary ordinals, rather than merely reals. Let \(\dot y\) be a name for a subset of an ordinal \(\mu\), and let \(p\) force \(\dot y\notin L\). Such a condition exists in the generic filter whenever the actual \(y\) is nonconstructible, since constructibility is first-order definable.

For any two conditions \(r_0,r_1\leq p\) one can find \(t_i\leq r_i\) and \(\xi<\mu\) such that \(t_0,t_1\) force opposite values of “\(\xi\in\dot y\)”. If not, for each \(\xi<\mu\) consider a decision below each \(r_i\). As opposite decisions are assumed impossible, every decision on either side gives the same value, so \(r_0\) decides the entire set \(\dot y\) to be the ground set
\[
\{\xi<\mu:r_0\Vdash\xi\in\dot y\}.
\]
This contradicts \(r_0\leq p\).

Starting below any prescribed extension of \(p\), perform ordinary Sacks fusion in \(L\). At stage \(n\) keep the first \(n\) splitting levels, and take the finite front of successor cones at the next splitting level. For every pair of distinct cones in that front, successively refine those two perfect subtrees so that they decide opposite values at some ordinal \(\xi\) as just shown. There are finitely many pairs, and further refinements preserve all earlier decisions. The union of the finitely many final subtrees preserves the earlier splitting levels and the chosen front, giving the next fusion condition. Record, in the ground model, all the distinguished ordinals and the two different forced values, together with the front.

The fusion limit \(q\) is perfect: the splitting levels protected at successive stages survive, and every node in the limit extends to a protected splitting node. The finite front records remain correct at \(q\). In a generic extension through \(q\), the set \(y\) therefore determines the unique member of each successive front through which the Sacks real passes. For the true member all recorded pairwise decisions using that member agree with \(y\). Every other member fails its record from the pair consisting of it and the true member. The corresponding finite nodes are nested along the generic branch, have unbounded finite lengths, and their union is exactly the Sacks real. The entire ground-model sequence of tables belongs to \(L[y]\), so \(s\in L[y]\).

Conditions \(q\) admitting such tables are dense below \(p\). Hence every nonconstructible actual set of ordinals in \(L[s]\) generates the entire extension:
\[
y\in L[s]\setminus L\quad\Longrightarrow\quad L[y]=L[s].
\tag{3}
\]
This is the classical Sacks minimality argument, written to avoid assuming that minimality for reals alone suffices.

If \(y\in L\), then \(L[y]=L\), and cone-homogeneity together with (1)–(2) gives the claimed closure. If \(y\notin L\), use (3) and (1). Consequently the only recognizable-degree classes are those of the constructible sets of ordinals and of all nonconstructible sets of ordinals. The latter includes \(s\). It is strictly above the former since \(s\notin L=\mathcal C^{L[s]}(\varnothing)\), and it is minimal.

## 4. Every intermediate extension of a one-real Cohen extension factors into at most one real at each step

We detail the Boolean-algebra point because it applies to an arbitrary set of ordinals \(y\), not just a real.

Let \(B\) be the complete Cohen Boolean algebra in \(L\), and let \(G\) be \(B\)-generic. By the standard intermediate model theorem for set forcing, for every set of ordinals \(y\in L[G]\) there is a complete subalgebra \(A\subseteq B\) in \(L\) such that
\[
L[y]=L[H],\qquad H=G\cap A,
\]
and \(L[G]\) is a generic extension of \(L[H]\) by the quotient of \(B\) by \(H\). Completeness of the subalgebra is understood in the ground model. This is the usual intermediate-model/factorization theorem for complete Boolean algebras (see, e.g., Jech, *Set Theory*, third millennium edition, the chapter on forcing and Boolean-valued models). It applies to \(L[y]\) because an ordinal-set-generated constructible model is an inner model of ZFC intermediate between the ground \(L\) and its set-forcing extension.

Fix a countable order-dense subset \(D\subseteq B^+\) in \(L\), such as the nonzero basic Cohen cylinder conditions. For \(b\in B\) let
\[
\pi_A(b)=\bigwedge\{a\in A:b\leq a\}.
\]
It is the least \(A\)-element above \(b\), and preserves arbitrary joins computed in \(L\): for any family \(\{b_i\}\), the statement that an \(a\in A\) is above \(\bigvee_i b_i\) is equivalent to its being above every \(\pi_A(b_i)\). The positive elements \(\pi_A(d)\) for \(d\in D\) form a countable dense subset of \(A^+\), since for any \(a\in A^+\) there is \(d\in D\) with \(0<d\leq a\).

In \(L[H]\), the quotient forcing can be presented by those \(b\in B^+\) satisfying \(\pi_A(b)\in H\), ordered by the inherited order (equivalently take the separative quotient). Indeed \(\pi_A(b)\in H\) holds exactly when \(b\) is compatible with every element of \(H\): if \(b\wedge a=0\) for some \(a\in H\), then \(b\leq\neg a\) and \(\pi_A(b)\leq\neg a\); and if \(\pi_A(b)\notin H\), its complement in \(A\) belongs to \(H\) and is disjoint from \(b\).

We show this quotient too has a countable dense subset. For \(b\) positive in the quotient, the ground-model equality
\[
\pi_A(b)=\bigvee\{\pi_A(d):d\in D,\ d\leq b\}
\]
holds by order-density of \(D\) and preservation of joins. A maximal antichain of \(A\) refining the right hand family below \(\pi_A(b)\), together with its complement if nonzero, is in \(L\). Since \(H\) is \(A\)-generic and contains \(\pi_A(b)\), it meets that antichain below \(\pi_A(b)\), and thus contains one \(\pi_A(d)\) with \(d\leq b\). This proves that the image of \(D\) in the quotient, with nonconditions removed, is dense. It remains countable in \(L[H]\). The Boolean completion of the quotient consequently has countable order-density as well.

In any ZFC model, a complete Boolean algebra with countable order-density forces either a trivial extension or an extension by one Cohen real, in the following local sense. Let \(a\) be the join of all its atoms. The generic decides \(a\) against \(\neg a\). In the first case it meets the maximal antichain of atoms below \(a\), hence contains an atom and belongs to the ground. Otherwise the generic lies in the atomless cone below \(\neg a\). That cone has countable order-density, and the countable Boolean subalgebra generated by a dense set is atomless (a positive element of the algebra has two disjoint nonzero dense elements below it). Every countable atomless Boolean algebra is isomorphic to the algebra of clopen subsets of Cantor space; its completion is the Cohen algebra. Thus the second case produces a Cohen extension. The argument applies equally to \(A\) over \(L\) and to the completion of the quotient over \(L[H]\).

It follows that for every set of ordinals \(y\in L[c]\):

1. \(L[y]=L\), or \(L[y]=L[d]\) for a Cohen real \(d\) over \(L\).
2. \(L[c]=L[y]\), or \(L[c]\) is a Cohen-real extension of \(L[y]\).

These assertions do not rely on choosing Cohen generators simultaneously for all \(y\); each fixed \(y\) is treated by the intermediate model theorem.

## 5. No nonzero minimal degree in the Cohen extension

Cohen forcing is weakly homogeneous (finite cylinders can be made compatible by a finite flip of coordinates). Applying part 2 of the preceding conclusion and Sections 2's (1)–(2), we obtain, in \(V=L[c]\),
\[
\mathcal C^V(y)=L[y]\cap\mathcal P(\mathrm{Ord})
\quad\text{for every set of ordinals }y.
\]
In particular the least degree consists exactly of the constructible sets of ordinals, and \(c\) is outside this degree.

Let \(y\) represent any nonzero degree. Then \(L[y]=L[d]\) for some Cohen real \(d\) over \(L\), by part 1 of Section 4. Split \(d\) into its even and odd coordinates \(d_0,d_1\). The product decomposition of Cohen forcing makes \(d_0\) Cohen over \(L\) and \(d_1\) Cohen over \(L[d_0]\), so
\[
L\subsetneq L[d_0]\subsetneq L[d]=L[y].
\]
The equality of the recognizable closure with constructibility for every oracle now converts these two strict inclusions into strict reducibility inequalities:
\[
[\varnothing]_{\mathrm{rec}}<[d_0]_{\mathrm{rec}}<[y]_{\mathrm{rec}}.
\]
This proves the asserted nonexistence of nonzero minimal degrees. In particular, if the degree domain is restricted to reals, the intermediary \(d_0\) still belongs to that domain.

## 6. Conclusion and prior-work boundary

The two constructions are standard set-forcing extensions of the constructible universe. Thus the theorem is a relative-independence answer to the ordinary nonzero-minimal-degree interpretation of the published question, rather than a claim that existence or nonexistence holds in every model. Both worlds have nonconstructible sets not in the zero recognized degree. This avoids using the degenerate \(V=L\) model for the negative answer.

We have explicitly used the source article's relativized OTM-computability theorem and definability of recognizing runs, the classical Sacks minimality and homogeneous-forcing arguments, and the classical intermediate-model theorem. The new point is their combination for this specific recognizable-closure question in the full domain of ordinal sets, with the Cohen quotient density checked explicitly. Public searches of the paper title, exact question and related terms, Schlicht's [publication list](https://philippschlicht.github.io/publications), two local problem-solution indexes, and the public search indexes for Hexagon, aiXiv and Transoperability did not identify the exact two-model conclusion. These searches are not a guarantee of priority. Other notions of recognizable degrees for ITTMs and ITRMs, including Carl's work on the recognizable jump, are distinct from the OTM reducibility with arbitrary ordinal parameters used here.
