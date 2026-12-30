# Critical cardinals need not be fully critical, even with dependent choice below the critical point

**Answer to the question in DKO §2, footnote 2.** This is a relative-consistency result, not an inconsistency of critical cardinals. In fact, one measurable cardinal suffices, and this is the exact consistency strength. The separation can occur arbitrarily high above the critical point while preserving all smaller dependent-choice principles.

## 1. Source question and results

Duncan–Karagila–Osinski, *Characterising large cardinals via compactness in ZF*, [arXiv:2612.26418v1](https://arxiv.org/pdf/2612.26418v1#page=3), §2, p. 3, footnote 2, ask whether ZF proves that a critical cardinal is fully critical. Their terminology is as follows:

- A cardinal \(\kappa\) is **critical** when there is an elementary map \(j:V_{\kappa+1}\to M\) with \(M\) a transitive set and \(\operatorname{crit}(j)=\kappa\). This is Hayut–Karagila's Definition 3.5 in *Critical cardinals*, Israel J. Math. 236 (2020), 449–472, [arXiv:1805.02533](https://arxiv.org/pdf/1805.02533#page=9), manuscript p. 9.
- It is **fully critical** when for every ordinal \(\theta>\kappa\) there is an elementary map \(j:V_\theta\to M\) into a transitive set, with critical point \(\kappa\). No target-model closure is required.

Theorem A. Suppose \(V\models\mathrm{ZFC}\), \(\kappa\) is measurable in \(V\), and \(\eta\ge\kappa+1\) is any ground ordinal. There is a set-forcing symmetric extension \(N\) of \(V\), with all ordinals of \(V\), such that:

1. \(N\models\mathrm{ZF}+\mathrm{DC}_{<\kappa}\), and \(\kappa\) is still a cardinal there.
2. \(V_\eta^N=V_\eta^V\). In particular, for every \(\kappa<\theta\le\eta\), \(N\) has an elementary embedding \(V_\theta^N\to M\) into a transitive set with critical point \(\kappa\), and the old criticality witness is still valid.
3. \(N\) has a \(\kappa\)-indexed family of two-element sets with no choice function, although every proper initial subfamily has a choice function.
4. In \(N\), \(\kappa\) is not fully critical. Indeed, there is some ordinal \(\theta_0>\eta\) such that none of the maps with domain \(V_\theta^N\), for \(\theta\ge\theta_0\), can have critical point \(\kappa\) and transitive target.

Thus, over ZF, the two elementary-embedding formulations differ, even with \(\mathrm{DC}_{<\kappa}\); replacing \(\kappa+1\) by any individually prescribed higher rank bound cannot repair the implication.

Theorem B. The theory
\[
\mathrm{ZF}+\exists\kappa\bigl(\kappa\text{ is critical but not fully critical}
\ \land\ \mathrm{DC}_{<\kappa}\bigr)
\]
is equiconsistent with ZFC + one measurable cardinal. On the other hand, ZF proves that a critical \(\kappa\) satisfying \(\mathrm{DC}_\kappa\) is fully critical. Thus the counterexample of Theorem A retains every strictly smaller dependent-choice principle, while dependent choice at \(\kappa\) itself suffices for the implication.

Here \(\mathrm{DC}_\alpha\) is the usual transfinite dependent-choice principle (choosing along all proper initial sequences of length below \(\alpha\)). In particular, \(\mathrm{DC}_\kappa\) implies both ordinary DC and \(\mathrm{AC}_\kappa\) for \(\kappa\)-indexed families.

## 2. A choice obstruction to an embedding with transitive target

Lemma. Work in ZF. Let \(\kappa\) be an infinite cardinal and let \(\vec A=\langle A_i:i<\kappa\rangle\) be a family of nonempty finite sets. Suppose every proper initial subfamily has a choice function but the entire family does not. If \(\theta>\kappa\) and \(\theta\) is sufficiently large that \(V_\theta\) contains \(\vec A\) and satisfies the following statement, then there is no elementary map \(j:V_\theta\to M\) with transitive target and critical point \(\kappa\):
\[
\forall\alpha<\kappa\;\exists f\ (f\text{ is a choice function for }\vec A\upharpoonright\alpha).\tag{1}
\]
Any \(\theta\) past the rank of \(\vec A\) and a finite margin (for example past \(\operatorname{rank}(\vec A)+\omega\)) is sufficient: each witness \(f\) is a subset of \(\kappa\times\bigcup_{i<\kappa}A_i\), with uniformly bounded rank, and checking its domain and membership properties is absolute.

Proof. Suppose such a \(j\) exists. All ordinals below \(\kappa\) are fixed, \(j(\kappa)>\kappa\), and transitivity of \(M\) implies that \(\kappa\in M\). By elementarity of (1), \(M\) has a choice function \(F\) for the initial \(\kappa\)-segment of \(j(\vec A)\). For each \(i<\kappa\), evaluation and transitivity give
\[
j(\vec A)(i)=j(A_i),\qquad F(i)\in j(A_i).\tag{2}
\]
For every finite \(A_i\) one has \(j(A_i)=j``A_i\). In detail, the assertion that a finite set consists precisely of a displayed finite list of its elements is true in the domain rank and is preserved by elementarity; the target is transitive. We do not select finite lists simultaneously. Consequently there is, for each \(i<\kappa\), a unique \(a\in A_i\) with \(j(a)=F(i)\), since an elementary map is injective. Replacement, using the two set parameters \(j,F\), forms the choice function
\[
i\longmapsto\text{the unique }a\in A_i\text{ with }j(a)=F(i).
\]
This contradicts the hypothesis. No choice principle, target closure, or additional absoluteness hypothesis is used. In (2), the statements that the relevant sets are functions and choice functions are bounded assertions about those sets; they are absolute from the transitive target. QED.

The same argument applies to families whose members are individually well-orderable of cardinality less than \(\kappa\), by using an individual well-ordering enumeration and the fact that its domain ordinal is fixed. The finite version will suffice here.

## 3. A high-rank symmetric model with a family of pairs

Let the ground \(V\) and \(\kappa,\eta\) be as in Theorem A. Choose an infinite regular ground cardinal \(\mu>\max(|V_\eta|,\kappa,\eta)\). Define
\[
I=\kappa\times 2\times\mu,\qquad
\mathbb P=\operatorname{Fn}_{<\mu}(I\times\mu,2),
\]
where a condition is a partial function of size less than \(\mu\), and the order is reverse inclusion. Write \(x_{i,n,\xi}\subseteq\mu\) for the Cohen set at index \((i,n,\xi)\in I\). The forcing is \(<\mu\)-closed by regularity of \(\mu\), hence adds no sequences of ground ordinals of length less than \(\mu\). In the full generic extension \(V[G]\), all these Cohen sets are pairwise distinct: for distinct indices, any condition can be extended to assign different values on some as yet unused bit coordinate. Every such assertion is forced, not merely true for some generics.

At each \(i<\kappa\), allow arbitrary permutations of the two rows \(n<2\), together with independent arbitrary permutations of the \(\xi<\mu\) coordinates within each row. More formally, let \(\mathcal G\) consist of all permutations of \(I\) of the form
\[
(i,n,\xi)\longmapsto(i,\sigma_i(n),\tau_{i,n}(\xi)),
\]
where \(\sigma_i\in\operatorname{Sym}(2)\) and \(\tau_{i,n}\in\operatorname{Sym}(\mu)\); the last bit coordinate of \(I\times\mu\) is left unchanged. These permutations act as forcing automorphisms. For \(S\subseteq\kappa\), let \(\operatorname{Fix}(S)\) be the subgroup acting identically on every index with first coordinate in \(S\). Let \(\mathcal F\) be the filter of subgroups generated by the \(\operatorname{Fix}(S)\) with \(|S|<\kappa\) in \(V\).

Every such subgroup is normal in \(\mathcal G\), since the group preserves the first coordinates. The filter is \(\kappa\)-complete, as the union of fewer than \(\kappa\) ground sets of size less than \(\kappa\) again has size less than \(\kappa\), by ground regularity of the measurable cardinal \(\kappa\). Let
\[
N=\mathrm{HS}_{\mathcal F}^{G}
\]
be the symmetric extension. The standard symmetric-extension theorem gives \(V\subseteq N\subseteq V[G]\) with \(N\) a transitive model of ZF with the same ordinals. Further, since \(\mathbb P\) is \(\kappa\)-closed (indeed \(<\mu\)-closed) and \(\mathcal F\) is \(\kappa\)-complete, Karagila's dependent-choice preservation lemma gives \(N\models\mathrm{DC}_{<\kappa}\). Precisely, *Preserving dependent choice*, [arXiv:1810.11301](https://arxiv.org/pdf/1810.11301#page=3), Lemmas 3.1–3.2 and their proof, show that the symmetric model is closed under sequences of length less than \(\kappa\) of its elements in \(V[G]\), hence inherits the indicated principles from the full ZFC extension.

For each \(i<\kappa\) and \(n<2\), define
\[
B_{i,n}=\{x_{i,n,\xi}:\xi<\mu\},\qquad
A_i=\{B_{i,0},B_{i,1}\}.
\]
Use the canonical set-names for these sets (pairs with the top condition), starting with the ordinary coordinate names for the Cohen sets. The names for \(x_{i,n,\xi}\) and \(B_{i,n}\) are hereditarily symmetric, since \(\operatorname{Fix}(\{i\})\) fixes each of them and all constituent non-ground coordinate names. The name for \(A_i\) is fixed by every member of \(\mathcal G\), since row permutations interchange its members and permutations within rows leave each \(B_{i,n}\) unchanged. The two members of \(A_i\) are nonempty and disjoint by the pairwise distinctness of all coordinate Cohen sets. The sequence \(\vec A=\langle A_i:i<\kappa\rangle\), with canonical ordinal indices, has an invariant hereditarily symmetric name and belongs to \(N\). For every \(\alpha<\kappa\) the choice function \(i\mapsto B_{i,0}\) for \(i<\alpha\) has a hereditarily symmetric name supported by \(\alpha\), so every proper initial segment has a choice function.

We show directly that no choice function for \(\vec A\) exists in \(N\), not just that it has no canonical choice function.

Suppose otherwise, and take a hereditarily symmetric name \(\dot f\) for such a function. As the assertion that it is a choice function for the given family is absolute upward to \(V[G]\), the ordinary forcing truth lemma supplies a condition \(p\in G\) forcing this assertion. Let \(S\subseteq\kappa\), \(|S|<\kappa\), be a support for \(\dot f\). Choose an index \(i\in\kappa\setminus S\). By strengthening \(p\) to a condition \(q\), decide \(\dot f(\check i)=\dot B_{i,n}\) for some \(n<2\).

For each row \(r<2\), let
\[
D_r=\{\xi<\mu:\exists t<\mu\ ((i,r,\xi,t)\in\operatorname{dom}(q))\}.
\]
These sets have cardinality less than \(\mu\). Choose the permutation \(\sigma_i\) interchanging the two rows, and for each row \(r\) choose \(\tau_{i,r}\in\operatorname{Sym}(\mu)\) with
\[
\tau_{i,r}[D_r]\cap D_{\sigma_i(r)}=\varnothing.\tag{3}
\]
Such a permutation exists in the ground, because there is room for an image of \(D_r\) disjoint from the smaller-than-\(\mu\) forbidden set, and a bijection between two subsets of size less than \(\mu\) extends to a permutation of \(\mu\). At all first coordinates other than \(i\), take the identity. The resulting automorphism \(\pi\) belongs to \(\operatorname{Fix}(S)\) and fixes \(\dot f\). By (3), at first coordinate \(i\), the domains of \(q\) and \(\pi(q)\) have no overlap; away from \(i\) these conditions agree. Their union is a condition. On the other hand, the forcing symmetry lemma gives
\[
\pi(q)\Vdash \dot f(\check i)=\pi(\dot B_{i,n})=\dot B_{i,1-n}.
\]
A common extension of \(q\) and \(\pi(q)\) would force the equality of the two members of \(A_i\), which are forced distinct. This is impossible. Therefore the whole family has no choice function in \(N\). Notice the use of the inner \(\mu\)-many coordinates in each row. Merely swapping two raw high Cohen subsets is insufficient for this argument, because one condition of length less than \(\mu\) can already distinguish both subsets; the inner permutations give actual compatibility (3).

## 4. Preserving the critical witnesses and destroying full criticality

Since \(\mathbb P\) adds no sequences of ordinals of length below \(\mu\) and each ground \(V_\beta\) with \(\beta\le\eta\) is well-orderable of cardinality less than \(\mu\), induction on \(\beta\le\eta\) gives
\[
V_\beta^{V[G]}=V_\beta^V.
\]
At a successor stage, the asserted cardinal bound lets one code any hypothetical new subset of the preceding ground rank by a sequence of bits of length less than \(\mu\); at limit stages use the definition of the rank union. By inclusion and transitivity, the same equality holds in \(N\). The forcing also preserves the ground cardinal \(\kappa<\mu\), and hence \(\kappa\) is a cardinal in the intermediate model.

In the ZFC ground, measurability supplies an elementary normal-measure ultrapower \(j_U:V\to M_U\). Its restriction to any ground \(V_\theta\) with \(\kappa<\theta\le\eta\) is an elementary map of the set structure \((V_\theta,\in)\) into the transitive set \(V_{j_U(\theta)}^{M_U}=j_U(V_\theta)\), with critical point \(\kappa\). Both the restriction and its target are ground sets. In \(N\), all of these maps remain valid witnesses, since their domain is the unchanged rank and truth of first-order formulas for a fixed set structure is absolute between the transitive models. The critical point and target transitivity are also absolute. In particular, this proves criticality by taking \(\theta=\kappa+1\); there is no need to lift the ultrapower through the forcing or to assume the target contains all relevant names.

In contrast, \(N\) contains the family of pairs constructed in §3, with all proper initial choice functions available but no full choice function. Apply the lemma of §2 inside \(N\) at ranks \(\theta\ge\theta_0\), where \(\theta_0\) is greater than \(\eta,\kappa,\operatorname{rank}(\vec A)+\omega\). Every such domain rank contains the witnesses for (1). No elementary embedding of that rank into any transitive set can have critical point \(\kappa\). This proves Theorem A and the desired negative relative-consistency answer.

This uses only one measurable cardinal. Since the proof is an ordinary set symmetric-forcing construction and the ground and target claims are set-structure statements, the usual forcing metatheorem yields the relative-consistency implication from \(\operatorname{Con}(\mathrm{ZFC}+\exists\kappa\text{ measurable})\); no assumption of a transitive ground model is added to the consistency strength.

## 5. Exact consistency strength and the dependent-choice threshold

For the converse consistency implication, suppose ZF has a critical \(\kappa\). Hayut–Karagila, cited in §1, Proposition 3.6, p. 9, prove that a critical cardinal admits a normal measure on \(\kappa\), obtained from the elementary embedding by \(U=\{X\subseteq\kappa:\kappa\in j(X)\}\). This is a nonprincipal \(\kappa\)-complete ultrafilter. Therefore \(\mathrm{ZF}+\exists\kappa\text{ critical}\) already entails the consistency of ZFC with a measurable cardinal via the standard inner model \(L[U]\), using \(U\) as a constructibility predicate. For clarity, the constructible hierarchy with a set predicate is an inner model of ZFC; the predicate is restricted to each stage, not inserted as a set of non-well-orderable parameters. Write \(K=L[U]\). Within the ambient universe, \(\mathcal P(\kappa)\cap K\) is a set and is contained in some level of the hierarchy by Replacement applied to least appearance ranks. Then the trace \(U\cap K\) belongs to \(K\) (at a later stage, use the predicate on that level and restrict to subsets of \(\kappa\)). It is a nonprincipal \(\kappa\)-complete ultrafilter as computed in \(K\), since subsets of \(\kappa\) and sequences belonging to \(K\) also belong to the ambient model. The ground cardinal \(\kappa\) is still an uncountable cardinal in \(K\). This is precisely the standard choiceless measurable-to-measurable consistency argument, discussed for example in Goldberg's [*Fudan notes on the Ultrapower Axiom*, p. 8](https://math.berkeley.edu/~goldberg/Slides/FudanNotes.pdf#page=8), as an exercise. Combining this with Theorem A gives the claimed equiconsistency.

Now suppose ZF holds, \(\kappa\) is critical, and \(\mathrm{DC}_\kappa\) holds. Let \(U\) be the same derived normal measure. For each \(\theta>\kappa\), form the set ultrapower \(\operatorname{Ult}(V_\theta,U)\). The principle \(\mathrm{AC}_\kappa\), implied by \(\mathrm{DC}_\kappa\), suffices for Łoś's theorem for this set structure: existential witness choices are made for a \(\kappa\)-indexed family of nonempty subsets of \(V_\theta\) on the relevant measure-one set, with arbitrary fixed values elsewhere. The quotient relation is extensional. It is well-founded because, using ordinary DC (also implied by \(\mathrm{DC}_\kappa\)), a non-well-founded set relation would have a descending countable chain. By countable choice select representatives for that chain. Countable completeness of \(U\) yields a common index where the representatives form a descending membership chain in \(V_\theta\), contradicting Foundation. Thus the Mostowski collapse gives a transitive-set target and an elementary map from \(V_\theta\). Its critical point is \(\kappa\): every function into an ordinal \(\alpha<\kappa\) is constant modulo \(U\) by \(\kappa\)-completeness, so all smaller ordinals are fixed inductively, while the class of the identity on \(\kappa\) belongs to the class of constant \(\kappa\) and is above every constant smaller ordinal, by uniformity. The collapsed image of \(\kappa\) is strictly above \(\kappa\). Since \(\theta\) was arbitrary, \(\kappa\) is fully critical. This part is the standard dependent-choice route to the ultrapower and is included only to locate the sharp boundary of the new counterexample.

## 6. Relation to previous work and scope

The main question is the explicit currently open implication stated in Duncan–Karagila–Osinski, arXiv:2612.26418v1, §2, footnote 2, not their Question 3.4 about chain compactness. Hayut–Karagila's earlier Definition 3.5 and Propositions 3.6–3.7 are the existing starting definitions and measure extraction; their p. 10 text points out possible strengthenings to larger initial ranks. Karagila–Yuan, *Critical embeddings*, Monatsh. Math. 211 (2026), 407–415, [published DOI](https://doi.org/10.1007/s00605-026-02215-0), [official PDF](https://eprints.whiterose.ac.uk/id/eprint/244229/8/s00605-026-02215-0.pdf), show that there need not be elementary ultrapower maps or closed target models in certain symmetric extensions. Failure of ultrapowers or target closure does not entail failure of full criticality: the definition in DKO has neither requirement. The present argument instead excludes **all** transitive-set-target embeddings past a fixed rank and leaves arbitrary preassigned smaller ranks unchanged. In particular, Karagila–Yuan, §4 discussion following Question 4.1 (official version, section 4, also [arXiv:2401.02951](https://arxiv.org/abs/2401.02951)), explicitly suggest analogous wreath-product symmetric systems using a partition of high Cohen subsets into countably many cells and support filters fixing whole cells. The high-Cohen rows in §3 use this familiar mechanism; we place the entire choice obstruction above a preassigned rank and apply it to an arbitrary embedding, rather than attempting to control which ultrapower or lift is available. The standard symmetric forcing and dependent-choice preservation mechanism is credited to these established sources; the choice pullback at §2 is the new application resolving the stated implication.

A bounded source/priority check examined DKO's exact current v1, Hayut–Karagila's original arXiv/source version, Karagila–Yuan's 2026 official final version, Karagila's dependent-choice preservation lemma, and targeted public searches for 'critical cardinal fully critical symmetric extension', 'critical but not fully critical', 'critical cardinal fully critical choice function', with queries restricted also to Hexagon. These searches did not locate an earlier matching separation theorem. The user repository's then-current main (`19b670f791f358064e35df1aaf9cd65b3853b4d5`) index contains prior work on DKO Q3.4 and related compactness/non-closure questions, but no matching critical-versus-fully-critical entry was located. This is not a claim to have exhaustively verified mathematical priority. All mathematical claims here are paper proofs and require expert review; no Lean verification or peer review is asserted.
