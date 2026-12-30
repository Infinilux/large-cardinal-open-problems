# Small deletions of generalized Baire space need not be continuous images of closed sets

**Source.** [Is there a condensation of a closed subset of \(\kappa^\omega\) onto \(\kappa^\omega\setminus A\) …?](https://mathoverflow.net/q/430658), MathOverflow 430658 (2022). The first question asks whether, for \(\aleph_1\le\kappa<\mathfrak c\) and \(A\subseteq\kappa^\omega\) of cardinality at most \(\kappa\), there is a continuous bijection from a closed subset \(F\subseteq\kappa^\omega\) onto \(\kappa^\omega\setminus A\). The second substitutes any closed \(B\subseteq\kappa^\omega\) of weight \(\kappa\) for the full space. The final question weakens the map to a continuous surjection. The ambient topology is the countable product of the discrete topology on \(\kappa\).

**Result.** In the Cohen model obtained by adding \(\aleph_2\) Cohen reals, there is a counterexample with \(\kappa=\aleph_1\) even to the continuous-surjection version. Thus the universally quantified assertions in all three questions are not theorems of ZFC, assuming ZFC is consistent. In particular there is no need to distinguish bijectivity from surjectivity for the obstruction. The relative consistency assertion is not a claim that ZFC proves the existence of such a counterexample in every model.

**Prior-answer screening.** The source question has no posted answers or comments (Stack Exchange API). [LeftToSolve's MO-430658 page](https://lefttosolve.com/p/mo-430658) was still open when checked, with a partially completed reduction and no accepted solution, and explicitly recognizes a counterexample under an additional set-theoretic hypothesis as an answer. Exact-source and title searches in WRS, the repository and public literature did not locate this counterexample. The facts about Cohen reals and the analytic Baire property used below are classical.

## 1. A general obstruction at \(\aleph_1\)

Work in ZFC and suppose
\[
   \operatorname{cov}(\mathcal M)>\aleph_1
\]
for the meager ideal on Cantor space \(2^\omega\). Suppose there is a set \(L\subseteq2^\omega\), \(|L|=\aleph_1\), which meets every meager subset of Cantor space in at most countably many points and meets every nonempty basic open set in uncountably many points. Thus \(L\) is a Luzin set with an additional local density property.

First, every analytic subset \(C\subseteq2^\omega\setminus L\) is meager in Cantor space. Otherwise, because analytic sets have the Baire property, there would be a nonempty basic open set \(U\) in which \(C\) is comeager. Then \(L\cap U\subseteq U\setminus C\), a meager subset of Cantor space (basic open sets in Cantor space are clopen). This contradicts the two hypotheses on \(L\).

Consequently \(2^\omega\setminus L\) cannot be a union of at most \(\aleph_1\) analytic subsets of Cantor space. For such sets would all be meager; adding the at most \(\aleph_1\) singletons in \(L\) would give a cover of Cantor space by \(\aleph_1\) meager sets, contradicting the covering number.

Identify Cantor space with its closed copy
\[
           K=\{0,1\}^\omega\subseteq\omega_1^\omega
\]
and use \(A=L\) in this copy. Suppose that for some closed \(F\subseteq\omega_1^\omega\) there were a continuous surjection \(f:F\to\omega_1^\omega\setminus A\).

Every sequence of countable ordinals is bounded below \(\omega_1\), by its regularity. Since
\[
    F=\bigcup_{\omega\le\alpha<\omega_1} F_\alpha,
                  \qquad F_\alpha=F\cap\alpha^\omega,
\]
and \(\alpha^\omega\) is a countable product of a countable discrete space, each \(F_\alpha\) is Polish (or empty) in its subspace topology, being closed in that product. The map \(f\), composed with the inclusion of its codomain into \(\omega_1^\omega\), is still continuous. Restrict \(f\) to
\[
               H_\alpha=F_\alpha\cap f^{-1}(K).
\]
This domain is closed in \(F_\alpha\), since \(K\) is closed in the ambient space; hence it too is Polish or empty. The map \(H_\alpha\to K\) is continuous, so its image \(C_\alpha=f[H_\alpha]\) is analytic in \(K\). These are subsets of \(K\setminus L\). Surjectivity gives
\[
                  K\setminus L=\bigcup_{\omega\le\alpha<\omega_1} C_\alpha,
\]
contradicting the preceding paragraph. Notice that we apply the analytic-image theorem only to maps between Polish spaces, not to a map whose domain is the full nonseparable generalized Baire space.

Since \(\aleph_1<\operatorname{cov}(\mathcal M)\le\mathfrak c\), the chosen parameter \(\kappa=\aleph_1\) obeys the required strict inequality. The set \(A\) has cardinality \(\aleph_1\). This directly disproves Question 1 in any model satisfying the stated obstruction. It disproves Question 2 as well, by taking \(B=\omega_1^\omega\) itself: the basic cylinders give a base of cardinality \(\aleph_1\), and the pairwise disjoint nonempty open sets determined by the first coordinate force the weight to be at least \(\aleph_1\). Finally, no continuous surjection exists in this example, independently of any requirement that the map be one-to-one.

## 2. Consistency of the hypotheses

Here are the forcing details, included to distinguish the local density property from the ordinary Luzin condition.

Start with a model of ZFC and force with \(\mathbb P=\operatorname{Add}(\omega,\omega_2)\), the finite partial maps from \(\omega_2\times\omega\) to \(2\), ordered by extension of information. The usual delta-system argument shows this forcing is ccc: any uncountable family of finite domains has an uncountable delta-system, and there are only finitely many assignments on the common finite root; two compatible assignments then have a common extension given by their union. Hence \(\omega_1\) and \(\omega_2\) are preserved. Denote its coordinate Cohen reals by \(c_\xi\), \(\xi<\omega_2\).

Every real in the extension is in a subextension using countably many coordinates from the ground model. Indeed for each of its countably many bits choose a maximal antichain deciding that bit; ccc makes every such antichain countable, so the union of all the finite supports of these conditions is a countable ground-model set of coordinates. Restricting the forcing to that support suffices to interpret the name.

In particular a Borel meager set may be enlarged to a meager \(F_\sigma\) set encoded as a sequence of closed nowhere dense sets, using a real code. Such a code is present in some countable-coordinate subextension. For closed sets in Cantor space, one may code by trees of finite binary sequences; the claims that the trees represent closed nowhere dense sets are absolute between the subextension and the full extension (every basic cylinder must have a subcylinder disjoint from the path set, a condition expressible on the finite tree levels). Equivalently, use closed nowhere dense sets presented by complements of coded dense open sets, where density is explicitly a statement about basic cylinders. If \(\xi\) is outside the support of the code, the product factorization makes \(c_\xi\) Cohen generic over the subextension containing the code, and so \(c_\xi\) avoids the coded union of closed nowhere dense sets.

It follows that no family of at most \(\aleph_1\) meager sets covers Cantor space: enlarge them to meager \(F_\sigma\) sets, choose a countable ground-model support for each real code, and choose \(\xi<\omega_2\) outside the union of these supports, which has cardinality at most \(\aleph_1\). The coordinate \(c_\xi\) is outside all the sets. Thus \(\operatorname{cov}(\mathcal M)\ge\aleph_2\). No upper bound is needed. If the ground model satisfies GCH, the standard count of names for reals gives \(\mathfrak c=\aleph_2\) and hence equality for the covering number.

Now put
\[
                   L=\{c_\xi:\xi<\omega_1\}.
\]
Two distinct coordinate reals are forced distinct: from every condition one can assign distinct values to their bits at a common previously unused index. Therefore \(|L|=\aleph_1\). The same countable-support argument shows \(L\) is Luzin: for any meager set, choose its coded meager \(F_\sigma\) superset; only the countably many coordinates in the support of its code can belong to it.

To obtain the additional local condition, fix a finite binary sequence \(s\) and any ordinal \(\delta<\omega_1\). From any forcing condition we can choose a coordinate \(\xi\) with \(\delta<\xi<\omega_1\) not occurring in its finite support, and extend the condition by assigning the first \(|s|\) bits of \(c_\xi\) to be exactly \(s\). Thus it is dense to force such a coordinate in the cylinder \([s]\) above \(\delta\). Genericity, for every \(s\) and every \(\delta\), yields an unbounded set of these coordinates in the preserved \(\omega_1\). Because the reals are pairwise distinct and \(\omega_1\) is regular, \(L\cap[s]\) has cardinality \(\aleph_1\).

All the hypotheses in Section 1 now hold. This forcing uses no large-cardinal assumptions.

The underlying classical Luzin-set observation also appears in Arnold W. Miller, [Descriptive Set Theory and Forcing](https://people.math.wisc.edu/~awmille1/res/dstfor.pdf), Chapter 13. The argument here uses it in combination with the countable-coordinate decomposition of closed subsets of \(\omega_1^\omega\).

## 3. Related exact characterization in ZFC

There is also a useful characterization underlying the obstruction. For any \(Y\subseteq\omega_1^\omega\), the following conditions are equivalent in ZFC:

1. \(Y\) is a continuous bijective image of a closed subset of \(\omega_1^\omega\).
2. \(Y\) is a continuous image of a closed subset of \(\omega_1^\omega\).
3. \(Y\) is a union of at most \(\aleph_1\) sets, each an analytic subset of some \(\beta^\omega\) for a countable \(\beta<\omega_1\).
4. \(Y\) is a union of at most \(\aleph_1\) sets, each a Borel subset of some \(\beta^\omega\) for a countable \(\beta<\omega_1\).

For (2) implies (3), use the closed Polish pieces \(F_\alpha\) from Section 1. Their images are separable: the image of a countable dense subset is dense in the image. The projection of a separable subspace onto each discrete coordinate is countable, since the projection of a countable dense set meets every occupied coordinate value. The union of these countably many countable coordinate sets is bounded in some countable \(\beta\). Thus each image is contained in \(\beta^\omega\) and is analytic there.

The classical Lusin–Sierpiński theorem that every analytic subset of a Polish space is the union of \(\aleph_1\) Borel sets proves (3) implies (4). One proof uses the closed witness presentation of an analytic set as a projection of a closed subset of \(Z\times\omega^\omega\): in each nonempty closed fibre select the lexicographically least branch, obtained by taking the least available digit at each stage. The graph of this selection is coanalytic, since its complement is the union of the complement of the closed witness relation and the projection of the Borel relation asserting a smaller witness. A coanalytic set is a union of \(\aleph_1\) Borel sets by the standard well-founded rank theorem. Project these Borel graph pieces into \(Z\), using Lusin–Souslin for the injective projection; each projected piece is Borel. The resulting \(\aleph_1\cdot\aleph_1=\aleph_1\) Borel pieces suffice. For the classical theorem, see also [Partitioning the real line into Borel sets](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/partitioning-the-real-line-into-borel-sets/DD73C7F01C60594B6C6B039A21227CD7), Introduction.

For (4) implies (1), enumerate the Borel pieces as \((B_\xi)_{\xi<\omega_1}\), allowing empty padding. Since every \(\beta^\omega\) is closed in the ambient \(\omega_1^\omega\), relative Borel pieces in it are Borel in the ambient space. Replace \(B_\xi\) with \(B'_\xi=B_\xi\setminus\bigcup_{\eta<\xi}B_\eta\). These are still Borel in their original countable-alphabet spaces, since \(\xi\) is countable. They form a disjoint cover of \(Y\). By the classical continuous-injective presentation theorem for Borel sets in Polish spaces, each \(B'_\xi\) is the continuous bijective image of a closed \(D_\xi\subseteq\omega^\omega\) (the empty set is represented by the empty closed set). Now
\[
 D=\big\{z\in\omega_1^\omega:
                 (z(1),z(2),\ldots)\in D_{z(0)}\big\}
\]
is closed: its complement restricted to each clopen cylinder of the first coordinate is open, using also the fact that \(\omega\) is a closed subspace of the discrete \(\omega_1\). On the cylinder indexed by \(\xi\), apply the continuous bijection for \(D_\xi\). Piecewise continuity follows because the cylinders form a clopen partition, and bijectivity holds because the target pieces are disjoint. This constructs the proposed condensation in (1). The implication (1) implies (2) is immediate.

In particular, for subsets of the embedded Cantor space, the criterion reduces to being a union of at most \(\aleph_1\) analytic (equivalently Borel) subsets of Cantor space. This explains why the Cohen–Luzin example defeats both mapping requirements at once.

**Independent review (28 December 2026).** Checked the exact three source questions, the countable-coordinate decomposition, the analytic Baire-property argument, the Cohen name-support and local Luzin density arguments, and the disjoint Borel-piece condensation. The Hexagon catalogue searches for `430658`, `condensation closed subset Baire space`, and `Cohen Luzin continuous surjection` returned no matching works. This is a complete relative-consistency counterexample and a ZFC characterization, not a proof that the counterexample exists in all ZFC models. It is an AI-reviewed paper proof, neither a Lean formalization nor human peer review. No exhaustive priority claim is made.
