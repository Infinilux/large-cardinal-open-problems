# Eventual preservation of the well-orderable power-set bound in Gitik's model

**Candidate paper proof; not peer-reviewed or Lean-verified.** This addresses the explicit supplementary question immediately following Problem 5.1 in Ikegami–Schlicht, [Forcing over choiceless models and generic absoluteness, arXiv:2212.14240, §5, p. 26](https://arxiv.org/pdf/2212.14240#page=26): can the failure of the Cohen-product and random-algebra absoluteness principles be extended to all set-generic extensions of their Gitik model, including non-wellorderable forcing? The answer below is affirmative for these two principles. It does not settle the absolute consistency question in Problem 5.1 or the Hechler-iteration version.

## 1. Result

Write \(V\) for the ZFC starting model and \(M=V(G)\) for precisely the Gitik symmetric model reconstructed in §4.4.1 of the source, with its standing assumptions. For every set partial order \(\mathbb K\in M\), there is an ordinal \(b\) such that in every \(M\)-generic extension \(M[H]\) by \(\mathbb K\), all initial ordinals of \(M\) above \(b\) remain initial ordinals, and for all sufficiently large initial ordinals \(\lambda\) of \(M[H]\),

\[
h^{M[H]}(\mathcal P(\lambda))=(\lambda^+)^{M[H]}.
\]

Here \(h\) is the Hartogs number; this bounds wellorderable subsets of the power set, not the cardinality of a wellordered power set. Consequently \(c_\lambda=\sup\{\gamma\in\mathrm{Card}:\gamma\hookrightarrow{}^\omega\lambda\}=\lambda\) eventually in every \(M[H]\), as sought in the source's §5.

## 2. Finite-support facts

We use the notation of Definitions 4.22–4.27, Lemmas 4.24 and 4.28, and Theorem 4.29 of [Ikegami–Schlicht](https://arxiv.org/pdf/2212.14240#page=24). Let \(\mathbb P_d\) be the Gitik forcing restricted to coordinates in \(d\), \(G_d\) its restricted generic. For finite \(\mathrm{cof}'\)-closed \(d\) this is the usual finite restriction; the restriction to each initial ordinal is also a complete subforcing. Write \(\mathbb P_{<\delta}, G_{<\delta}\) for the latter. Three established facts of the construction:

1. Each hereditarily symmetric name has a finite closed support. If the names in an atomic formula all have supports contained in finite closed \(d\), its truth is determined by \(G_d\) (Lemma 4.28). The set of conditions of \(\mathbb P_d\) forcing that formula in the full forcing is in the ground, and testing the generic against it gives truth. Membership between the indicated name-values is absolute to the symmetric model.
2. For a ground strongly compact \(\theta\in d\), the factorization of \(\mathbb P_d\) at \(\theta\) has first factor \(\mathbb P_{d\cap\theta}\), and its quotient adds no bounded subsets of \(\theta\) (Lemma 4.24). The identification of the first generic with the restriction, not merely an abstract isomorphism of forcing algebras, is part of the construction: Apter–Dimitriou–Koepke, [The first measurable cardinal can be the first uncountable regular cardinal at any successor height, proof of Theorem 2.5, pp. 7–9 of the preprint](https://www.math.uni-bonn.de/people/koepke/Preprints/The_first_measurable_cardinal_can_be...pdf), give the dense embedding whose first component is the low-coordinate restriction.
3. The uncountable successor initial ordinals of \(M\) are precisely the ground strongly compact cardinals (Theorem 4.29(2)).

**Coordinate recovery.** A finite restriction generic \(G_d\) is recoverable from its tuple of coordinate functions \(z_\alpha=\bigcup\{t(\alpha):(t,T)\in G_d\}\) for \(\alpha\in d\). For coordinates below the first strongly compact, the initial factor consists of finitely many finite collapse approximations, with the filter recoverable from the unions. If higher coordinates occur, factor at the first strongly compact as in fact 2, using the classification of the coordinates actually present. The proof of Apter–Dimitriou–Koepke, Theorem 2.5, factors at the cut whether or not the cut itself belongs to the finite domain. In the low-coordinate extension, the upper factor is the dense tree forcing with synchronized finite stems and ultrafilter successors. Low \(\mathrm{cof}'\)-parameters are determined by the already fixed coordinate functions, as in the definition of the quotient in Apter–Dimitriou–Koepke. Full finite-domain conditions are dense. The higher tuple is a joint branch reaching every finite stem length. A full-domain tree condition belongs to the generic precisely when its stem is an initial part of this branch and the branch follows the tree: one implication follows from directedness and arbitrarily long stems; for the converse, such a condition is compatible with every full-domain generic condition, by taking a sufficiently long common node of the branch and intersecting the trees above it. Their successor sets at a common node are members of the same ultrafilter, since parameters are either in that node or in the fixed lower generic. The intersection is therefore a valid tree. The dense set of conditions extending or incompatible with any given condition now proves the converse. This determines the quotient filter and the original filter by the dense embedding. In particular, any model of ZFC containing two restricted generics collectively covering \(d\) can recover \(G_d\), uniformly in \(d\). This assertion does not assume the two restrictions are mutually generic.

## 3. Joint capture by a bounded block and a finite restriction

Suppose \(s\) is a finite closed support containing a ground strongly compact \(\theta\), and \(\delta<\chi<\theta\) satisfy \(s\cap\theta\subset\delta\), \(\chi\) ground inaccessible and \(|\mathbb P_{<\delta}|^V<\chi\). One can choose \(\chi\) above any prescribed bound below \(\theta\): by the description of the conditions as finite stems and trees on them, the initial restriction has size at most \(2^{|\delta|+\aleph_0}\), and \(\theta\) is a limit of inaccessibles.

Set \(s_0=s\cap\theta\), \(W=V[G_{s_0}]\), \(W'=V[G_s]\). Fact 2 says \(W'\) adds no bounded subsets of \(\theta\) over \(W\). Since \(\mathbb P_{s_0}\) is the complete restriction of \(\mathbb P_{<\delta}\) and the generics agree under projection, \(G_{<\delta}\) over \(W\) is generic for the usual quotient \(\mathbb L=\mathbb P_{<\delta}/G_{s_0}\). Use the standard representation by the suborder of ground conditions compatible with the first filter. In \(W\) this quotient and a wellordering of its underlying set are present, and it has size less than \(\chi\), being represented by a subset of the ground initial forcing. Thus \(W'\) has no new subsets of \(\mathbb L\), in particular no new dense subsets of this fixed quotient. The same quotient filter is consequently generic over \(W'\). It follows that the joint model

\[
U=V[G_s,G_{<\delta}]=W'[G_{<\delta}]
\]

is a small set-forcing extension of \(W'\). The inaccessible \(\chi\) remains inaccessible in \(W\) by smallness of the first restriction and in \(W'\) since changes to regularity, cardinality or power sets below \(\chi\) would be coded by a bounded subset of \(\theta\). Finally the quotient of size less than \(\chi\) preserves its inaccessibility in \(U\models\mathrm{ZFC}\). By coordinate recovery, every finite closed \(d\subseteq s\cup(\mathrm{Reg}\cap\delta)\) has \(G_d\in U\), uniformly in \(d\). We have not assumed that the whole original symmetric model belongs to \(U\).

## 4. Arbitrary forcing decision-table bound

In \(V\), fix a hereditarily symmetric name for the underlying set \(K\) of \(\mathbb K\). Enumerate its immediate subnames as \((\dot p_\xi:\xi<\mu)\) in the ground ZFC model. In the actual \(G\) their evaluations cover \(K\); extra evaluations and repetitions are allowed. Each has a finite closed support \(d_\xi\); choose a ground sequence of these supports. There are only set-many subnames. Choose an ordinal \(b_0\) greater than \(\mu,\omega\) and every coordinate occurring in \(\bigcup_{\xi<\mu}d_\xi\). This bound depends only on the original forcing name, not on any later \(\mathbb K\)-name, condition or target ordinal. The enumeration need not exist in \(M\) itself.

Let \(\lambda\ge b_0\) be an initial ordinal in \(M\), and put \(\theta=(\lambda^+)^M\), a strongly compact in \(V\) by fact 3. We claim that in every \(\mathbb K\)-generic extension,

\[
M[H]\models \theta\not\hookrightarrow\mathcal P(\lambda).
\]

If not, the ZF forcing theorem gives a name \(\dot F\in M\) and condition \(p_*\) forcing an injection \(\theta\to\mathcal P(\lambda)\). Form in \(M\), using its set-forcing relation and Separation, the decision table
\[
R=\{(i,p,\alpha,e):i<\theta,\ p\in K,\ p\le p_*,\ \alpha<\lambda,\ e<2,\quad
p\Vdash_{\mathbb K} \text{ the indicator of }\alpha\in\dot F(i)\text{ equals }e\}.
\]
No maximal antichains, simultaneous choices of nice names, or wellorder of \(K\) were used in \(M\). Choose a hereditarily symmetric name for the single set \(R\), with finite closed support \(s\), enlarged to include \(\theta\). Choose \(\delta<\theta\) containing \(s\cap\theta\), all \(d_\xi\), and \(b_0\), and choose a ground inaccessible \(\chi<\theta\) above \(\lambda,\delta,\mu,|\mathbb P_{<\delta}|^V\). This is possible although \(s\) may contain coordinates above \(\theta\): its portion below \(\theta\) is finite.

Use \(U\) of §3. For any ordinal quadruple \((i,\xi,\alpha,e)\), the assertion
\[
(i,\dot p_\xi^G,\alpha,e)\in R
\]
is determined by \(G_{s\cup d_\xi}\), by fact 1 applied to membership in \(\dot R\) with the individual name \(\dot p_\xi\) and check names for the other coordinates. Consequently the external code
\[
R^*=\{(i,\xi,\alpha,e):(i,\dot p_\xi^G,\alpha,e)\in R\}
\]
belongs to \(U\). For uniformity, in \(V\) take the ground array, indexed by the displayed set of ordinal quadruples, of subsets of \(\mathbb P_{s\cup d_\xi}\) forcing the atomic formula. This uses the forcing relation of Lemma 4.28 and ground Replacement/Separation. In \(U\), recover those finite restricted filters uniformly from the two generics (§3), test each array entry for meeting its filter, and define \(R^*\) by Separation. We never assert that the enumeration \((\dot p_\xi^G)\) is in \(M\) or that the actual name-values of every \(\dot p_\xi\) belong to the auxiliary model.

The rows \(R_i^*\subseteq\mu\times\lambda\times2\) are pairwise distinct. If \(i\ne j<\theta\), strengthen \(p_*\) to a condition \(q\) deciding a distinguishing \(\alpha<\lambda\) and the two different membership bits. Such \(q,\alpha\) exist by the forcing theorem applied to the forced inequality of the two subsets. Some \(\dot p_\xi^G=q\), so the rows differ at a tuple with that \(\xi,\alpha\). This needs no simultaneous choices. Hence \(R^*\) gives an injection in \(U\) of the ordinal \(\theta\) into \(\mathcal P^U(\mu\times\lambda\times2)\). But \(\chi\) is inaccessible in \(U\), \(\mu,\lambda<\chi\), and this power set has size strictly less than \(\chi<\theta\). Contradiction. Preservation of the cardinality of \(\theta\) in this auxiliary model is not needed.

## 5. Eventual preservation and failure of both absoluteness principles

The claim implies for each \(M\)-cardinal \(\lambda\ge b_0\) that \((\lambda^+)^M\) cannot collapse in \(M[H]\). Otherwise it would inject into an ordinal below it, hence into \(\lambda\) using old bijections, and into \(\mathcal P(\lambda)\). All sufficiently large successor cardinals are therefore preserved. Limit cardinals above the cutoff are suprema of preserved initial ordinals and are preserved as well. A noncardinal cannot become an initial ordinal on passing to an outer model with the same ordinals. Increase the fixed cutoff to obtain eventual agreement of cardinals and their successors. For each such \(\lambda\), singleton subsets yield \(\lambda\hookrightarrow\mathcal P(\lambda)\) and the claim gives the exact Hartogs bound \(\lambda^+\). Coding graphs via the ZF bijection \(\omega\times\lambda\cong\lambda\) yields \(c_\lambda=\lambda\).

For every cardinal \(\lambda\) sufficiently far above the cutoff, \(\lambda\) is an \(\omega\)-strong limit: for each smaller cardinal \(\nu\) beyond the cutoff, \(c_\nu=\nu\), while smaller cardinals below it are bounded by one fixed later cardinal with that property. Choose such a \(\lambda\) in \(M[H]\). Under either family \(\mathbb C_\lambda\) (Cohen products) or \(\mathbb R_\lambda\) (random algebras), the source's Assumption 4.9(a),(c) gives an injection of the forcing into \(\lambda^\omega\) and niceness. If its extension admitted an injection of \(\lambda^+\) into the reals, niceness would give an injection of \(\lambda^+\) into \((\lambda^\omega)^\omega\cong\lambda^\omega\) already in \(M[H]\), impossible. This contradicts Theorem 4.13(1) under either respective unrestricted absoluteness principle. Therefore neither \(A_{\mathbb C^*}\) nor \(A_{\mathbb R^*}\) holds in any set-generic extension of this Gitik model.

## 6. Scope and priority

The source's Lemma 4.31 captures an ordinal code which itself is in the symmetric model. For arbitrary \(K\), an enumeration of its name-values is external to that model. The new bounded-block plus finite-support joint capture handles precisely this issue, without assuming a wellorder of \(K\) or independence of arbitrary restrictions. The conclusion is stronger than bounding countable ordinal sequences: it bounds the whole power set in the Hartogs sense. It does not settle the Hechler version, the full consistency question 5.1, or alternative constructions from an almost huge cardinal.

Checked the current arXiv text (including the §5 explicit supplementary question), the referenced Apter–Dimitriou–Koepke construction, the repository's existing topic manifest/recent commits, and public indexed searches for the exact Gitik/all-set-generic-extensions absoluteness question including terms targeting WRS/Hexagon/aiXiv. No matching complete proof was located in those searches; exhaustive live external archive searches were unavailable. The established finite-coordinate facts and last absoluteness implication are credited to the source papers. The new candidate contribution is the uniform arbitrary-poset decision-table capture argument.
