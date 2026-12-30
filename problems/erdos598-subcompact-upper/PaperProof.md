# A subcompact upper bound for the countable-subset obstruction in Erdős Problem 598

**Candidate paper proof; independent internal mathematics review passed. Not externally peer-reviewed or Lean-verified.** We lower the known hypothesis for a negative model and obtain a stronger fixed-cardinal partition relation. The relative independence phenomenon itself is prior; the exact consistency strength remains open.

## 1. Exact statement and sources

Erdős Problem 598 ([catalogue and source discussion](https://erdosproblems.ai/wiki/problems/set_theory/E0598), original Erdős 1987 Problem 8, printed pp. 225–226) asks, with \(\chi=(2^{\aleph_0})^+\), whether for every infinite cardinal \(m\) there exists \(c:[m]^\omega\to\chi\) such that \(c''[A]^\omega=\chi\) for every \(A\in[m]^\chi\). We use **cardinality** \(\aleph_0\), not order type \(\omega\), for the subsets; we also cover the convention including finite subsets, denoted \([A]^{\le\omega}\).

Fanxin Wu's [MathOverflow answer, 24 May 2026](https://mathoverflow.net/questions/511508/on-erd%c5%91s-problem-598/511626) obtains relative independence using Garti–Hayut from \(I_1\), records the lower bound \(0^\sharp\), and explicitly leaves the consistency strength of the opposite partition relation open. Wu discusses Laver's stronger huge-cardinal result with \(m=\aleph_3\), but expresses uncertainty about its countable cardinality versus order-type convention. We need not resolve that ambiguity. The earlier [April 2026 threshold note](https://www.ulam.ai/research/erdos598.pdf) also uses the Magidor-cardinal obstruction from Garti–Hayut.

Our input is Eskew–Hayut, *On the consistency of local and global versions of Chang's conjecture*, [arXiv:1607.04904, §3, Theorem 17, pp. 5–6](https://arxiv.org/pdf/1607.04904#page=5). Their theorem concerns ordinary Chang's conjecture and uses colorings of finite subsets. We prove that the subcompactness/Levy-product argument works for **all countable subsets** when its lower collapse parameter is uncountable.

**Theorem.** Assume ZFC + GCH + a \((+2)\)-subcompact cardinal. There is a set-forcing extension satisfying CH in which, for every
\[
 F:[\aleph_4]^{\le\omega}\longrightarrow\aleph_3,
\]
there is an \(A\subseteq\aleph_4\) with \(|A|=\aleph_2\) such that
\[
 |F''[A]^{\le\omega}|\le\aleph_1. \tag{1}
\]
The same statement holds for \([A]^\omega\).

In particular \(\aleph_4\to[\aleph_2]^\omega_{\aleph_2}\) and \(\aleph_4\to[\aleph_2]^{\le\omega}_{\aleph_2}\). Indeed regard a coloring into \(\aleph_2\) as one into \(\aleph_3\), extending arbitrarily to finite subsets if needed. Since CH holds, \(\chi=\aleph_2\). Thus the universal-in-\(m\) Erdős assertion has a negative instance already at \(m=\aleph_4\) in this extension. We improve the consistency-strength upper bound, not claim relative independence as new.

## 2. Forcing and source cardinal bookkeeping

Use Eskew–Hayut Definition 16 and Theorem 17: for every predicate \(C\subseteq H(\kappa^{++})\), \((+2)\)-subcompactness gives an elementary embedding
\[
 j:(H(\rho^{++}),\in,\bar C)\to(H(\kappa^{++}),\in,C)
\]
with \(\operatorname{crit}(j)=\rho<\kappa\) and \(j(\rho)=\kappa\). The source height follows also from the definition with arbitrary cardinal source height: the largest cardinal of the target structure is \(\kappa^+\), with predecessor \(\kappa\), and by elementarity the largest cardinal of the source is \(\rho^+\), so its height is \(\rho^{++}\).

As in their proof, \(\rho\) is measurable and in particular inaccessible. The seed \(\rho\in j(\rho)\) derives a nonprincipal \(\rho\)-complete ultrafilter on all ground subsets of \(\rho\), since \(H(\rho^{++})\) contains all those subsets and their sequences of length \(<\rho\). For completeness use such a sequence and elementarity; for nonprincipality use that every ordinal below \(\rho\) is fixed. Inaccessibility is computed correctly by the source structure and transfers to \(\kappa\) in the target, which also computes it correctly. In particular \(\kappa\) is inaccessible.

Set \(\mu=\omega_1\). For each inaccessible \(\mu<\eta<\kappa\) let
\[
 L_\eta=P_\eta\times Q_\eta,\quad
 P_\eta=\operatorname{Col}(\mu,\eta^+),\quad
 Q_\eta=\operatorname{Col}(\eta^{++},\kappa).
\]
Use the Levy collapse by partial functions from the smaller regular cardinal into the larger cardinal with domains of size less than the smaller, ordered by extension (stronger = larger partial function). Under GCH, \(|P_\eta|=\eta^+\), \(|Q_\eta|=\kappa\), and \(Q_\eta\) is \(<\eta^{++}\)-closed. Both factors and their product are countably closed. Since \(|P_\eta|<\eta^{++}\), the standard Easton lemma gives \(<\eta^{++}\)-distributivity of the ground tail over the first extension. In particular \(\eta^{++}\) remains a cardinal. The total forcing has size \(\kappa\) and preserves \(\kappa^+\) and \(\kappa^{++}\). The first collapse turns \(\eta^+\) into cardinality \(\mu\) and the second turns \(\kappa\) into cardinality \(\eta^{++}\), collapsing all intervening cardinalities. Thus in the extension
\[
 (\eta^{++})^V=\aleph_2,\quad
 |(\eta^+)^V|=\aleph_1,\quad
 |\kappa^V|=\aleph_2,\quad
 (\kappa^+)^V=\aleph_3,\quad
 (\kappa^{++})^V=\aleph_4.
\]
Countable closure preserves \(\omega_1\), adds no reals and preserves CH; it adds **no new countable sequences of ground ordinals**. These standard cardinal calculations are precisely the ones in source Theorem 17 with \(\mu=\omega_1\).

We prove that some such product forces the following, where the symbolic ordinals denote check names:
\[
 \forall F:[\kappa^{++}]^{\le\omega}\to\kappa^+\
 \exists A\subseteq\kappa^{++}\quad
 |A|=\eta^{++}\ \wedge\ |F''[A]^{\le\omega}|<\eta^{++}. \tag{2}
\]
This then gives (1).

## 3. Coding counterexamples in the subcompact structures

Assume, toward contradiction, that none of these \(L_\eta\)'s forces (2). The product is weakly homogeneous: given two conditions in a factor, coordinatewise permutations of the target ordinal can match the values on overlapping coordinates, so some automorphic image of the first is compatible with the second. Hence if any condition forces the negation of (2), whose parameters are check ordinals, the top condition forces its negation. By the maximum principle choose in the ZFC ground for every inaccessible \(\mu<\eta<\kappa\) an \(L_\eta\)-name \(\dot F_\eta\) forced to be a counterexample to (2).

For every \(\eta\) in this range and ground \(a\in[\kappa^{++}]^{\le\omega}\), choose a maximal antichain of \(L_\eta\) deciding \(\dot F_\eta(\check a)\), labeled by the decided ordinal below \(\kappa^+\). Write \(N_{\eta,a}\) for this labeled antichain. This is a concrete ordinal-name code. Since \(|L_\eta|=\kappa\), its conditions and each such code have hereditary cardinality at most \(\kappa^+\); they belong to \(H(\kappa^{++})\). Every such \(a\) also belongs there because \(\kappa^{++}\) is regular and \(a\) is bounded within it. Code the predicate
\[
 C(\eta,a,N)\quad\text{iff}\quad N=N_{\eta,a}
\]
by finite tuples in \(H(\kappa^{++})\), with \(\mu,\kappa\) designated as parameters by tags if needed. The whole coloring-name family need not belong to \(H(\kappa^{++})\), and is **not** claimed to do so.

The predicate is asserted to give a unique valid labeled maximal antichain for every indicated \(\eta,a\). It is first-order to check this: the actual product \(L_\eta\) is definable from \(\mu,\eta,\kappa\), all its conditions and its subsets of cardinality \(\le\kappa\) are in \(H(\kappa^{++})\), and all label maps have hereditary size \(<\kappa^{++}\). Cardinal calculations below that height and countability of its ordinal subsets are absolute. In particular a comparison
\[
 p\Vdash N_{\eta,a}<N_{\eta,a'}
\]
is expressed as follows: for each antichain member \(q\) of the first code and \(r\) of the second, if some product condition extends \(p,q,r\) simultaneously then the label of \(q\) is strictly less than the label of \(r\). This is the actual forcing comparison by maximality; it involves only the product and two individually small name codes.

Apply subcompactness to this predicate, with \(j\) as in §2. We have \(j(\mu)=\mu\), since \(\omega_1\) is computed correctly by both hereditary-size structures, or simply because the measurable critical point is above \(\omega_1\). The reflected predicate supplies, for every inaccessible \(\mu<\zeta<\rho\) and every \(b\in[\rho^{++}]^{\le\omega}\), a unique labeled maximal antichain \(M_{\zeta,b}\) of
\[
 L_\zeta^\rho=\operatorname{Col}(\mu,\zeta^+)\times
                  \operatorname{Col}(\zeta^{++},\rho),
\]
whose labels are ordinals below \(\rho^+\). These are valid actual ordinal-name codes: all conditions and relevant subsets of these products, the individual label maps, and all comparison witnesses are elements of \(H(\rho^{++})\) by the same hereditary-size argument. The source and target structures thus compute the comparison test exactly. We do not need to assert that the reflected labels witness a counterexample to any entire partition relation at \(\rho\).

## 4. The countable-subset modification of the descending-tail construction

Take \(A=j''(\rho^{++})\) in the ground universe. Its size is \(\rho^{++}\), preserved by \(L_\rho\). The chosen counterexample name at \(\eta=\rho\) therefore satisfies
\[
 1_{L_\rho}\Vdash
    |\dot F_\rho''[\check A]^{\le\omega}|\ge\check{\rho^{++}}.
\]
In fact equality follows from GCH in the ground, \((\rho^{++})^\omega=\rho^{++}\), and no new countable subsets; only the lower bound is needed. By Choice in the generic extension and the maximum principle, fix names \(\langle\dot a_\xi:\xi<\rho^{++}\rangle\) for countable subsets of \(\check A\) with
\[
 1_{L_\rho}\Vdash
    \dot F_\rho(\dot a_\xi)<\dot F_\rho(\dot a_\zeta)
       \quad(\xi<\zeta<\rho^{++}). \tag{3}
\]

As in Eskew–Hayut Th17, construct for \(\xi<\rho^{++}\) product conditions \(p_\xi=(q_\xi,r_\xi)\) and ground \(a_\xi\in[A]^{\le\omega}\) so that the \(r_\xi\)'s form a decreasing sequence and \(p_\xi\Vdash\dot a_\xi=\check a_\xi\). At a stage first take a lower bound \(r\) for previous tail conditions using \(<\rho^{++}\)-closure of \(Q_\rho\), and extend \((1,r)\) to decide \(\dot a_\xi\) as a ground countable subset. This last step is justified even for an arbitrary countably infinite set of nontrivial countable order type: \(L_\rho\) is countably closed, adds no such subsets, and conditions deciding an actual ground value are dense. Equivalently decide an enumeration and decide its finitely or countably many entries in a recursion with a lower bound.

Because \(|P_\rho|=\rho^+\) and \(\rho^{++}\) is regular, thin to a set of indices of size and order type \(\rho^{++}\) on which \(q_\xi=q_*\) is constant. Reindex in increasing order. Now \(p_\zeta\) extends \(p_\xi\) whenever \(\xi<\zeta\). Therefore (3) gives
\[
 p_\zeta\Vdash
    \dot F_\rho(\check a_\xi)<\dot F_\rho(\check a_\zeta)
       \quad(\xi<\zeta<\rho^{++}). \tag{4}
\]

Here is the key extension beyond the source's finite-subset proof. Define
\[
 b_\xi=\{t<\rho^{++}:j(t)\in a_\xi\}.
\]
It is a ground set of cardinality at most \(\aleph_0\), belonging to \(H(\rho^{++})\), as does a ground finite or \(\omega\)-length enumeration. Applying \(j\) to this enumeration and using that \(j\) fixes every finite index and \(\omega\), we get
\[
 j(b_\xi)=j''b_\xi=a_\xi. \tag{5}
\]
This covers **all cardinality-countable subsets**, not only subsets of order type \(\omega\). Countable closure of the collapse product above ensured that each \(a_\xi\) is a ground set to which this operation is applicable.

## 5. Reflection and the exact ordinal Erdős–Rado step

For every \(\xi<\zeta<\rho^{++}\), (4) and the predicate coding of §3 imply that the target structure satisfies
\[
 \exists\eta\in(\mu,\kappa)\ (\eta\text{ inaccessible})\
 \exists p\in L_\eta\
       (p\Vdash N_{\eta,a_\xi}<N_{\eta,a_\zeta}).
\]
A witness is \(\eta=\rho,p=p_\zeta\). By (5) and elementarity, the source structure satisfies
\[
 \exists\eta\in(\mu,\rho)\ (\eta\text{ inaccessible})\
 \exists s\in L_\eta^\rho\
       (s\Vdash M_{\eta,b_\xi}<M_{\eta,b_\zeta}). \tag{6}
\]
By the absolute comparison check these are actual forcing comparisons. For each pair choose a witness \((\eta,s)\). There are at most \(\rho\) possibilities: all conditions \(s\in L_\eta^\rho\) lie in \(V_\rho\), since the partial functions have size \(<\rho\) and their domain and range ordinals are below the regular \(\rho\), even after finite tuple coding. Inaccessibility gives \(|\rho\times V_\rho|=\rho\).

The ordinal Erdős–Rado theorem \((2^\rho)^+\to(\rho^++1)^2_\rho\) gives, by GCH, a homogeneous set \(H\subseteq\rho^{++}\) of **order type** \(\rho^++1\), not merely cardinality \(\rho^+\). For precision a proof of this standard sharpened pair version is as follows. Given a coloring of \([\rho^{++}]^2\) into \(\rho\), take an elementary submodel of a sufficiently high \(H_\theta\), of size \(\rho^+=2^\rho\), containing the coloring and all ordinals below \(\rho^+\), and closed under sequences of length \(\le\rho\). Such a model exists by the usual continuous Skolem-hull construction of length \(\rho^+\), since \((2^\rho)^\rho=2^\rho\). Its intersection with \(\rho^{++}\) is a proper initial segment with supremum \(\delta\), because it contains all of \(\rho^+\) and any ordinal it contains below \(\rho^{++}\) has an enumeration by \(\rho^+\) in the model. Thus \(\delta\) is not in the model. Recursively choose increasing \(\alpha_i\) in that initial segment, \(i<\rho^+\), such that each later \(\alpha_j\) has color with each earlier \(\alpha_i\) equal to the color of \(\{\alpha_i,\delta\}\). At stage \(j\) the prior sequence and its desired color sequence belong to the model by its closure (their cardinality is at most \(\rho\)); the set of possible next ordinals is definable from those sequences and contains \(\delta\) externally. It thus has some member in the model by elementarity. The construction yields the required end-homogeneous sequence; thin it to \(\rho^+\) indices with a common color, using \(\rho^+\)-regularity, and append \(\delta\) to get a homogeneous set of order type \(\rho^++1\).

Let \((\eta_*,s_*)\) be the fixed witness color on \(H\) for (6). The single condition \(s_*\in L_{\eta_*}^\rho\) forces an increasing sequence
\[
 \langle M_{\eta_*,b_\xi}:\xi\in H\text{ in increasing order}\rangle
\]
of ordinals below the ground ordinal \(\rho^+\). The length is the ground ordinal \(\rho^++1\). This is impossible in any generic extension: a larger ordinal cannot order-embed into a smaller ordinal, whether or not cardinalities change. The contrary assumption about all the \(L_\eta\)'s is false. This proves (2) and hence the theorem.

## 6. Strength, prior work and precise limits

The hypothesis is GCH plus one \((+2)\)-subcompact cardinal. Eskew–Hayut §3 immediately after Definition 16 explicitly place this finite level below full supercompactness: full supercompactness is equivalent to subcompactness at every height, and under GCH appropriate finite-degree supercompactness gives the indicated finite-degree subcompactness. Thus the new upper-bound hypothesis is much lower in the standard hierarchy than the huge and \(I_1\) assumptions discussed for the countable-subset problem. We state GCH explicitly, without attributing any new theorem to preservation of supercompactness by a GCH forcing. The exact consistency strength and a new lower bound are not obtained.

The Eskew–Hayut finite-subset theorem and proof are credited: our result is their method extended to cardinality-countable subsets plus the application to the previously studied Erdős problem. An ordinary two-cardinal Chang instance alone does not show that all countable subsets of its witness are controlled, which is why the no-new-sequences and (5) arguments are necessary.

We do not settle the smallest possible \(m\) (we use \(m=\aleph_4\)), or the stronger \(\aleph_3\) relation at our weaker hypothesis. Earlier independence by Wu/Garti–Hayut and Laver's huge-cardinal result are prior; only the reduced upper bound and strengthened all-countable-subset relation asserted here are new candidate contributions.

Bounded prior check (30 December 2026): primary Eskew–Hayut §3 Th17, the published Laver reference discussed in MO 511508, the Erdős problem and Wu claim index, and Chojecki's April 2026 threshold note were examined. Targeted queries for "Erdős Problem 598" with "subcompact" and "countable subsets" with "subcompact" / "Chang's Conjecture" did not identify this countable extension of Th17 or a matching weaker upper bound. Repository default-branch code search at b24872c had no explicit E0598 result or corresponding subcompact bound. This is bounded negative evidence, no exhaustive priority claim.


## 7. Application: Chang reflection with external countable closure

The same generic extension satisfies a closure strengthening of the ordinary Chang instance in Eskew–Hayut Theorem 17. Unlike ordinary elementary-submodel reflection, the strengthened statement below permits countably infinitary operations chosen in the ambient extension.

First record the relevant cardinal arithmetic in this particular extension. Write \(\mathbb P=L_\eta\) for the product selected by §5, and use \(V[G]\) for the extension. Then
\[
 (\aleph_1)^\omega=\aleph_1,\qquad
 (\aleph_2)^\omega=\aleph_2,\qquad
 (\aleph_3)^{\aleph_1}=\aleph_3,\qquad
 2^{\aleph_3}=\aleph_4. \tag{7}
\]
The first equality follows from CH. The second follows because the regular ground cardinal \(\eta^{++}\) becomes \(\aleph_2\), ground GCH gives \((\eta^{++})^\omega=\eta^{++}\), and the product adds no countable sequences of ground ordinals. For the third, \(\aleph_3\) is the preserved ground ordinal \(\kappa^+\). A name for an \(\omega_1\)-sequence in \(\kappa^+\) can be coded by \(\omega_1\) many labeled antichains of the ground forcing of size \(\kappa\) (below a condition if needed, or by a total name obtained with a default value). Each code is a subset of \(\mathbb P\times\kappa^+\), of size at most \(\kappa\). In the ground GCH,
\[
 ((\kappa^+)^\kappa)^{\omega_1}
   =(\kappa^+)^\kappa=(2^\kappa)^\kappa=\kappa^+,
\]
which also bounds the total number of sequence-name codes, including conditions. The cardinal \(\kappa^+\) is preserved, so the upper bound holds in \(V[G]\); the reverse inequality is immediate. Similarly nice names for all subsets of \(\kappa^+\) are coded by subsets of \(\kappa^+\times\mathbb P\), of which there are only \(2^{\kappa^+}=\kappa^{++}\) in the ground. Preservation of \(\kappa^{++}\) and Cantor's theorem give the fourth equality.

**Corollary.** Work in this extension. Let \(\mathcal M\) be any structure of cardinality \(\aleph_4\) in a countable first-order language with a distinguished subset \(B\) of cardinality \(\aleph_3\) (adjoin a unary predicate for \(B\)). Given any countable family of additional finitary or countably infinitary operations on its universe, there is an elementary substructure \(N\prec\mathcal M\) with
\[
 |N|=\aleph_2,\qquad |N\cap B|=\aleph_1,
\]
closed under the specified operations on all finite or countable tuples from \(N\) in the ambient extension. The operations need not be originally in the language or definable in \(\mathcal M\). In particular for every countable-language expansion of \((H(\aleph_4),\in)\) there is such an \(N\) with
\[
 |N|=\aleph_2,\qquad |N\cap\aleph_3|=\aleph_1,\qquad {}^\omega N\subseteq N.
\]

**Proof.** Add a collection of first-order Skolem functions for \(\mathcal M\) to the specified operations, using Choice in \(V[G]\). Partial operations may be totalized by a fixed default element; the closure conclusion then holds on their original domains. Likewise any operation on cardinality-countable subsets can be treated as an operation on finite or countable tuples by taking their ranges. Fix a set \(C\subset B\) of size \(\aleph_1\). For every subset \(b\) of the universe of size at most \(\aleph_0\), let \(H_b\) be the closure of \(b\cup C\) under this family. Construct the closure by \(\omega_1\) stages, taking all values on finite or countable tuples at successors and unions at limits. The first equality of (7) bounds each stage and their union by \(\aleph_1\); countable sets of stages are bounded in \(\omega_1\), so the union is closed under the operations. This construction is monotonic in \(b\).

By the third equality of (7), fix an injection \(e:[B]^{\le\aleph_1}\to\aleph_3\). Also identify the universe of \(\mathcal M\), by a bijection, with \(\aleph_4\). Apply (1) to the coloring
\[
 b\longmapsto e(H_b\cap B).
\]
It gives a set \(A\) of cardinality \(\aleph_2\) in the universe for which the collection of distinct \(H_b\cap B\), as \(b\) varies over \([A]^{\le\omega}\), has size at most \(\aleph_1\). Put
\[
 N=\bigcup\{H_b:b\in[A]^{\le\omega}\}.
\]
Then \(A\subseteq N\); the second equality of (7) gives \(|N|\le\aleph_2\). Its intersection with \(B\) is the union of at most \(\aleph_1\) sets of size at most \(\aleph_1\), and contains \(C\). It therefore has size exactly \(\aleph_1\). To verify closure, take a finite or countable tuple from \(N\); choose a set \(b\in[A]^{\le\omega}\) containing the union of witnesses for all its entries (a countable union of countable sets). Monotonicity puts the whole tuple in \(H_b\). The operation value belongs to \(H_b\subseteq N\). In particular \(N\) is closed under the first-order Skolem functions, which gives \(N\prec\mathcal M\).

For the special case, \(H(\aleph_4)\) has size \(\aleph_4\): by the fourth equality of (7), all well-founded extensional relation codes with distinguished root, on ordinals of size at most \(\aleph_3\), number at most \(\aleph_4\), and every hereditarily \(<\aleph_4\)-sized set is recovered from one such code by collapse. The lower bound follows from the ordinals below \(\aleph_4\). Take \(B=\aleph_3\) and include the additional countably infinitary operation sending each countable tuple of elements of \(H(\aleph_4)\) to the tuple itself as a set. Its value belongs to \(H(\aleph_4)\), by regularity of that cardinal. Closure under this operation is external countable closure \({}^\omega N\subseteq N\). \(\square\)

The intermediate hull argument is ordinary Skolem closure with cardinal arithmetic; it is not claimed as a novel general lemma. Its purpose is to give a further concrete reflection consequence of the all-countable-subset strengthening proved in §§2–5 **in the same subcompact extension**, rather than just the ordinary finitary Chang instance. The MO 511508 discussion explicitly mentions the related use of countably closed submodels to obtain a countable-subset color omission. The Eskew–Hayut preprint's Theorem 17 uses finite colorings and does not state the external countable-closure conclusion for that forcing. Targeted searches for countably closed Chang reflection from subcompactness identified the ordinary subcompactness arguments and general reflection results, but not this exact parameter pattern with the same hypothesis. No independent priority claim for countably closed Chang reflection in general is made.



## 8. Uniform strengthening at any smaller regular collapse parameter

The same argument is not specific to the countable case. Under the hypotheses of the theorem, fix any infinite regular ground cardinal \(\mu<\kappa\), where \(\kappa\) is \((+2)\)-subcompact. There is an extension, preserving \(\mu\) and adding no sequences of ground ordinals of length \(<\mu\), in which
\[
 \mu^{<\mu}=\mu,\quad
 (\mu^+)^{<\mu}=\mu^+,\quad
 (\mu^{++})^\mu=\mu^{++},\quad
 2^{\mu^{++}}=\mu^{+3}
 \tag{8}
\]
and for every
\[
 F:[\mu^{+3}]^{<\mu}\longrightarrow\mu^{++}
\]
there is \(A\in[\mu^{+3}]^{\mu^+}\) such that
\[
 |F''[A]^{<\mu}|\le\mu. \tag{9}
\]
Here the successors in (8)–(9) are computed in the extension. For \(\mu=\omega\) this specializes to the finitary combinatorial reflection in the source; genuine new instances concern uncountable \(\mu\).

For verification, use the products \(P_\eta\times Q_\eta\) of §2 with the first collapse parameter now equal to this \(\mu\), for inaccessible \(\mu<\eta<\kappa\). The GCH sizes remain \(\eta^+\) and \(\kappa\), respectively, and the product is \(<\mu\)-closed. The same Easton-lemma and cardinal-preservation argument gives \(\mu^+=(\eta^{++})^V\), \(\mu^{++}=(\kappa^+)^V\) and \(\mu^{+3}=(\kappa^{++})^V\) in the extension.

In the contradiction predicate of §3 mark the ordinal \(\mu\) by a unary singleton tag. For the reflected structure write its designated ordinal as \(\bar\mu\). Since
\[
 j(\bar\mu)=\mu<\kappa=j(\rho),
\]
elementarity and strict order preservation give \(\bar\mu<\rho\); it is fixed by \(j\), so \(\bar\mu=\mu<\rho\). Consequently the chosen inaccessible \(\rho\) is in the permitted collapse-index range. Replace the countable-subset domains in the predicate by cardinality-\(<\mu\) subsets. These are still individually in the indicated hereditary-size structure, and \(<\mu\)-closure ensures no new such subsets of ground ordinals. The ordinal-name codes and comparison test are unchanged. At stage \(\xi<\rho^{++}\) of the descending-tail construction, decide the name for a \(<\mu\)-sized subset as a ground set, using density, or decide a name for an enumeration of some length \(<\mu\) and use \(<\mu\)-closure. The enumeration of its preimage \(b_\xi\) under \(j\) has length \(<\mu<\operatorname{crit}(j)\); hence (5) again follows from elementarity. The thinning and the pair-color witness \((\eta,s)\) of (6) do not depend on the size of the input subsets, and still use the same ordinal Erdős–Rado theorem with \(\rho\) colors. This proves (9).

For (8) the first two identities follow from ground GCH, the absence of new \(<\mu\)-sequences and preservation of the relevant cardinals. For example each ground set of sequences from \((\eta^{++})^V\) of length \(<\mu\) has cardinality \(\eta^{++}\) in \(V\), since \(\eta^{++}=2^{\eta^+}\) there, and its bijection with that ordinal remains valid. The remaining two identities follow from the same name counts as (7): the ground number of length-\(\mu\) labeled-antichain sequence codes with labels below \(\kappa^+\) is at most \(((\kappa^+)^\kappa)^\mu=\kappa^+\), and the number of nice subset-name codes is at most \((2^{\kappa^+})^V=\kappa^{++}\).

Thus §7 yields more generally \((\mu^{+3},\mu^{++})\twoheadrightarrow(\mu^+,\mu)\) with elementary witnesses closed under any prescribed family of at most \(\mu\) operations of arities \(<\mu\), even externally specified. Use a language of size at most \(\mu\), a fixed \(C\subseteq B\) of size \(\mu\), closure hulls \(H_b\) for \(b\) of size \(<\mu\) by \(\mu\) stages, and inject \([B]^{\le\mu}\) into \(\mu^{++}\) by (8) for the coloring. Regularity of \(\mu\) makes a union of \(<\mu\) witnesses again of size \(<\mu\); the hulls have size \(\mu\) by (8). Finally \((\mu^+)^{<\mu}=\mu^+\) bounds the total hull union, and (9) bounds the number of different intersections with \(B\) by \(\mu\). The special case for \(H(\mu^{+3})\) has external closure under every length-\(<\mu\) sequence, by adding the sequence-forming operations of all such lengths. As before \(2^{\mu^{++}}=\mu^{+3}\) gives the required size of this hereditary-size universe. These are separate forcing extensions for each choice of regular ground \(\mu<\kappa\), not a simultaneous global reflection assertion.



---

# Supplement: exact equivalent formulations in ZFC

# ZFC: weak omission, bounded range and countably closed Chang hulls

Mathematical supplement to the subcompact upper bound for Erdős Problem 598. This is an elementary encoding observation clarifying the relation between the original question and Fanxin Wu's stronger partition relation; it is not a solution of the adjacent-cardinal upper-bound question and is not a separate counted result.

## 1. Exact equivalence

Work in ZFC and write \(\mathfrak c=2^{\aleph_0}\) and \(\chi=\mathfrak c^+\). Fix any cardinal \(m\geq\chi\). Write \([A]^\omega\) for subsets of **cardinality** \(\aleph_0\), of arbitrary countable order type, and \([A]^{\leq\omega}\) for all finite or countably infinite subsets.

The following statements are equivalent.

1. Every \(c:[m]^\omega\to\chi\) has an \(A\subseteq m\) of cardinality \(\chi\) with \(c''[A]^\omega\ne\chi\).
2. Every \(f:[m]^{\leq\omega}\to\chi\) has an \(A\subseteq m\) of cardinality \(\chi\) with \(\sup f''[A]^{\leq\omega}<\chi\).
3. For every sufficiently large regular \(\theta>m\) and every structure \(\mathcal H\) expanding \((H_\theta,\in)\) in a countable language (allowing additional named parameters), there is \(M\prec\mathcal H\) with
   \[
   |M|=|M\cap m|=\chi,\qquad {}^\omega M\subseteq M,\qquad |M\cap\chi|\leq\mathfrak c.
   \]

By regularity of \(\chi\), the bound in (2) is equivalently at most \(\mathfrak c\) many colors; restricting (2) to \([m]^\omega\) gives the same result. This is the positive partition relation (a negative instance of the original all-colors assertion) in [Erdős Problem 598](https://erdosproblems.ai/wiki/problems/set_theory/E0598). When CH holds, the adjacent \(m=\omega_3\) strong relation appears in [Wu's MathOverflow Q3](https://mathoverflow.net/questions/511508/on-erd%c5%91s-problem-598/511626); the subcompact theorem establishes these equivalents in a CH extension at \(m=\omega_4\), not \(\omega_3\). Although that forcing model satisfies CH, the equivalence itself is a theorem of ZFC alone. It requires the cardinality convention for countable subsets.

## 2. A universal continuum-coloring and order-type coding: (1) implies (2)

We first need Garti–Hayut’s coding-reals fact, [*Magidor cardinals*, arXiv:1508.04903v3, Lemma 1.1(c), p. 5](https://arxiv.org/pdf/1508.04903v3#page=5). We give an alternate elementary proof of the fact that there is a map
\[
 r:[m]^\omega\longrightarrow\mathfrak c
\]
that takes every one of its \(\mathfrak c\) values on \([T]^\omega\) for every infinite \(T\subseteq m\).

To construct it, choose by Zorn's lemma a maximal family \(\mathcal C\subseteq[m]^\omega\) of pairwise almost disjoint sets (distinct members have finite intersection). For each \(C\in\mathcal C\), list all pairs \((B,\xi)\) with \(B\in[C]^\omega\) and \(\xi<\mathfrak c\) in a sequence of length \(\mathfrak c\). At the stage for \((B,\xi)\) choose a new \(u\in[B]^\omega\) and assign \(r_C(u)=\xi\). This is possible: \(|[B]^\omega|=\mathfrak c\), and every earlier stage uses fewer than \(\mathfrak c\) keys, whether or not the continuum is regular. Assign 0 to any remaining member of \([C]^\omega\). For distinct \(C,C'\in\mathcal C\), the domains \([C]^\omega\) and \([C']^\omega\) are disjoint, so the \(r_C\)'s can be combined into \(r\), assigning 0 to unused inputs. Given infinite \(T\), choose a countably infinite \(T_0\subseteq T\); maximality supplies some \(C\) with \(B=T_0\cap C\) infinite (otherwise \(T_0\) could be added). For every \(\xi<\mathfrak c\), the construction of \(r_C\) supplies a subset of \(B\) of that color, proving the fact.

Now, for each countable ordinal \(\beta<\omega_1\), define ordinals
\[
 \sigma_\beta=\omega^2\cdot(\beta+1),\qquad \gamma_\beta=\sigma_\beta+\omega.
\]
They are countable; \(\sigma_\beta>\beta\) because \(\omega^2\beta\geq\beta\) and the final summand \(\omega^2\) is nonzero. The \(\gamma_\beta\)'s are pairwise distinct: if \(\beta<\beta'\) then \(\sigma_\beta+\omega<\sigma_\beta+\omega^2\leq\sigma_{\beta'}\). Thus \(\gamma_\beta\) uniquely codes \(\beta\), and the interval \([\sigma_\beta,\gamma_\beta)\) has order type \(\omega\).

Given \(f:[m]^{\leq\omega}\to\chi\), for each \(b\in[m]^{\leq\omega}\) fix a surjection \(e_b:\mathfrak c\to f(b)+1\); this is possible since \(f(b)<\mathfrak c^+\). Define \(c:[m]^\omega\to\chi\) as follows. If \(u\) has order type \(\gamma_\beta\), take the initial segment \(b\) of order type \(\beta\) and the final segment \(d\) corresponding to the indices \([\sigma_\beta,\gamma_\beta)\). Put
\[
 c(u)=e_b(r(d)).
\]
Both segments are uniquely decoded from \(u\) and its order type, and \(d\) is countably infinite. On unused order types let \(c(u)=0\).

By (1), choose \(A\) of size \(\chi\) omitting a color \(\alpha\) for \(c\). Replace it with its first \(\chi\) elements \(A'\). Its order type is exactly the regular uncountable cardinal \(\chi\), so any \(b\in[A']^{\leq\omega}\) is bounded in \(A'\). Write \(\beta=\operatorname{otp}(b)\). Select from \(A'\) strictly above all of \(b\) a filler \(p\) of order type \(\tau=\operatorname{otp}([\beta,\sigma_\beta))\). Then \(\beta+\tau=\sigma_\beta\), and \(b\cup p\) is countable, so is still bounded in \(A'\). Choose \(T\) of order type \(\omega\) in the tail above \(b\cup p\). For every \(\xi<\mathfrak c\), the universal coloring supplies a \(d\in[T]^\omega\) with \(r(d)=\xi\). Since \(T\) has order type \(\omega\), so does \(d\). Hence \(u=b\cup p\cup d\) has order type exactly \(\beta+\tau+\omega=\gamma_\beta\), lies in \([A']^\omega\), and decodes to precisely \(b,d\). Therefore \(e_b(\xi)=c(u)\ne\alpha\). As this holds for every \(\xi<\mathfrak c\), \(\alpha\notin f(b)+1\), which means \(f(b)<\alpha\). Thus all colors of \(f\) on \([A']^{\leq\omega}\) are strictly below the same \(\alpha<\chi\), proving (2).

The construction works for empty and finite \(b\); it explicitly uses countable sets of different ordinal order types and does not identify cardinality-countable with order-type-\(\omega\). No assumption about the size or regularity of the continuum was made.

## 3. (2) implies (3)

Fix the indicated \(\mathcal H\). Expand it if necessary by constants for \(m,\mathfrak c,\chi\) and choose a fixed countable list of finitary Skolem functions in the ambient universe. The reduct of an elementary submodel of that expansion is elementary in the originally specified structure. Since \(\theta\) is regular uncountable, every countable sequence of members of \(H_\theta\) is itself in \(H_\theta\).

For every \(b\in[m]^{\leq\omega}\), construct \(H_b\subseteq H_\theta\) as a countably closed Skolem hull of \(b\) and the named constants. Start with their finitary Skolem hull, then for \(\omega_1\) stages take the finitary Skolem closure of the preceding stage together with all its countable sequences, using unions at limits. This deterministic construction is monotone in \(b\); at each stage and at the final union its size is at most \(\mathfrak c\), because \(\mathfrak c^\omega=(2^\omega)^\omega=\mathfrak c\). Countable subsets of stages of the construction are bounded in its length \(\omega_1\), so the final hull satisfies \({}^\omega H_b\subseteq H_b\) and \(H_b\prec\mathcal H\).

Let \(f(b)=\sup(H_b\cap\chi)\). As \(|H_b|\leq\mathfrak c\), this ordinal is less than \(\chi\). Apply (2) to find \(A\subseteq m\) of size \(\chi\) and a single bound \(\alpha<\chi\) for all values \(f(b)\), \(b\in[A]^{\leq\omega}\). Define
\[
 M=\bigcup_{b\in[A]^{\leq\omega}}H_b.
\]
For any countably many elements of this union, choose countably many corresponding indexing sets \(b_i\) and put \(b=\bigcup_i b_i\). Then \(b\in[A]^{\leq\omega}\), and monotonicity places every one of these elements in \(H_b\). Hence \(M\) is closed under countable sequences and the fixed Skolem functions, so \(M\prec\mathcal H\). Since \(\chi=\mathfrak c^+\) is regular, \(\chi^\omega=\chi\): each countable sequence is bounded and the number using any fixed bound below \(\chi\) is at most \(\mathfrak c^\omega=\mathfrak c\). Thus \(|M|\leq|[A]^{\leq\omega}|\cdot\mathfrak c=\chi\). As \(A\subseteq M\cap m\), equality holds both for \(|M|\) and \(|M\cap m|\). The uniform bound on the suprema gives \(M\cap\chi\subseteq\alpha+1\), so \(|M\cap\chi|\leq\mathfrak c\).

For completeness, such a countably closed elementary \(M\) contains every real, viewing reals as elements of \({}^\omega 2\): the ordinals 0 and 1 are in \(M\), so countable closure puts each function \(\omega\to 2\) in \(M\). Choose a fixed bijection \(g:\mathfrak c\to{}^\omega 2\) in \(H_\theta\), and include it and \(\mathfrak c,\chi\) among the named parameters (or use elementarity to select a bijection in \(M\)). This is legitimate because \(\theta>m\geq\chi\), so the graph and its requisite hereditary data have size at most \(\mathfrak c\). Since each real \(r\) belongs to \(M\), the unique \(\xi<\mathfrak c\) with \(g(\xi)=r\) belongs to \(M\) by elementarity. Thus \(\mathfrak c\subseteq M\). For any nonzero \(\beta\in M\cap\chi\), elementarity supplies in \(M\) a surjection \(h:\mathfrak c\to\beta\), since one exists in \(H_\theta\). For each \(\xi<\mathfrak c\), elementarity puts \(h(\xi)\) in \(M\), so \(\beta\subseteq M\). Hence \(M\cap\chi\) is an initial segment; it is proper exactly when its size is at most \(\mathfrak c\).

## 4. (3) implies (2), and completion

For any \(f:[m]^{\leq\omega}\to\chi\), choose a sufficiently large regular \(\theta>m\) with \(f\in H_\theta\) and apply (3) to the structure naming \(f,m,\mathfrak c,\chi\). Put \(A=M\cap m\). Then \(|A|=\chi\). Every countable \(b\subseteq A\) is an element of \(M\): choose a finite or countable enumeration, use countable closure (with padding in the finite nonempty case) and elementarity for taking ranges, and handle the empty set by definability. Therefore \(f(b)\in M\cap\chi\) by elementarity. That intersection is of cardinality at most \(\mathfrak c\) and hence bounded in \(\chi\), giving (2). Finally (2) implies (1) by extending a coloring arbitrarily to finite subsets and observing that a bounded range misses a color.

## 5. Scope and credit

The universal-coloring lemma is precisely Garti–Hayut, *Magidor cardinals*, Lemma 1.1(c), credited above. Their [Theorem 1.8(a)–(b), pp. 9–10](https://arxiv.org/pdf/1508.04903v3#page=9) uses a similar code on a countable terminal segment to strengthen omission to a small range on full-sized witnesses for Magidor bounded-subset colorings; Garti’s [arXiv:2610.34189, Theorem 1.2](https://arxiv.org/abs/2610.34189) further analyzes that setting. The formulation here is a local fixed-\(m\) adaptation for the exact unbounded-domain Erdős question and the countably closed elementary-hull consequence, using the simpler enumeration of all ordinals below any one original color. This short supplement is supplied as a transparent equivalence and downstream interpretation, not as a separate priority claim. Its novelty is not necessary for the subcompact upper bound. Wu's MO discussion already points out the countably closed elementary-submodel sufficient direction; the explicit reverse coding (using an elementary almost-disjoint family construction) records why the stronger range bound and the weak original omission are equivalent in ZFC at any fixed cardinal. Neither this equivalence nor the main theorem establishes the adjacent \(\omega_3\) instance from subcompactness or its exact consistency strength.
