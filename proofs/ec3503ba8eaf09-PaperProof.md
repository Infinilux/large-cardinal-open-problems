# No nonconstructible real is implicitly definable over L when its finite beth hierarchy is countable

**Complete candidate paper proof. The earlier internal review covers §§1–7. Section 8 adds a paper argument for the exact domain bound. No external peer review or Lean verification is claimed.**

## Abstract

Carl, Schlicht and Welch asked whether the class of ordinarily OTM-recognizable sets of ordinals can properly contain the sets implicitly definable over L, highlighting the earlier question of Hamkins and Leahy concerning 0#. We prove that if every finite L-beth of omega is countable in V, then every real implicitly definable over L belongs to L. In particular, if 0# exists, it is ordinarily recognizable but not implicitly definable over L. The proof uses simultaneous reflection of the fixed first-order formula with every possible real predicate, compression of the resulting infinitary Boolean expression entirely in L, and two mutually generic collapses of its finite-depth syntax inside V. In either collapse extension, nonemptiness becomes absolute as a countable Borel problem. Under the same finite-beth hypothesis, any at most countable family of solutions is constructible, and every nonconstructible solution lies on a perfect set of nonconstructible solutions. Assuming \(0^\#\) exists, the least domain allowing a uniquely implicitly defined predicate with \(0^\#\) as its first \(\omega\) bits is exactly \(\omega_1^V\).

## 1. Source, definitions and exact claim

M. Carl, P. Schlicht and P. Welch, *Recognizable sets and Woodin cardinals: computation beyond the constructible universe*, Ann. Pure Appl. Logic 169 (2018), 312–332, [DOI 10.1016/j.apal.2017.12.007](https://doi.org/10.1016/j.apal.2017.12.007). See the [accepted manuscript, Definition 3.11, p.10](https://research-information.bris.ac.uk/ws/portalfiles/portal/139035019/Recognizable_sets_and_Woodin_cardinals_20171203_.pdf#page=11) and [Question 5.4, p.19](https://research-information.bris.ac.uk/ws/portalfiles/portal/139035019/Recognizable_sets_and_Woodin_cardinals_20171203_.pdf#page=20). J. D. Hamkins and C. Leahy, *Algebraicity and implicit definability in set theory*, [Notre Dame J. Formal Logic 57 (2016), 431–439](https://doi.org/10.1215/00294527-3542326), [arXiv:1305.5953v2, paragraph immediately after Corollary 8, p.9](https://arxiv.org/pdf/1305.5953v2#page=9), explicitly ask about 0# as a subset of the natural numbers, separately from their later question concerning membership in Imp.

CSW Question 5.4 in the accepted manuscript asks for consistency of a recognizable set of ordinals which fails to be implicitly definable over L. It cites the earlier question whether 0# itself is implicitly definable over L. In [arXiv:1512.06101v1, Question 3.23(1)–(2), pp.11–12](https://arxiv.org/pdf/1512.06101v1#page=12), the corresponding second question explicitly permits any real Turing-equivalent to 0#. This is not the numbering of v1 Question 5.4.

Implicit definability of a real x means that some standard finite first-order formula φ(U,β) in the language of membership expanded by a unary predicate U, using an ordinal parameter β, has, in V, exactly one real z ⊆ ω with (L,∈,z) satisfying φ, namely x. All quantifiers of φ range over L; the real z is an external predicate, not an extra element of its domain. Recognizability here has the ordinary total-on-inputs OTM meaning, with ordinal parameters as in the cited paper.

**Theorem.** In ZFC, assume that every L-cardinal beth_n^L(ω), for finite n, is countable in V. Then any real implicitly definable over L belongs to L. Consequently, assuming 0# exists, 0# is not implicitly definable over L. The same holds of any real Turing-equivalent to 0#. In particular, relative to ZFC + “0# exists” (thus, for example, relative to ZFC + a measurable cardinal), the answer to printed Q5.4 is affirmative. The Hamkins–Leahy question about direct implicit definability of 0#, and the Turing-equivalence variant in CSW v1 Q3.23(2), have negative answers.

The converse to the first sentence is elementary: given x ∈ L, use the ordinal index of x in the canonical set-like well-order of L and require U(n) iff n belongs to that designated constructible set. Thus under the finite-beth assumption, exactly the constructible reals are implicitly definable over L.

## 2. Simultaneous reflection for external real predicates

**Lemma 1.** Fix φ(U,β), with U unary and β an ordinal, as above. There is an ordinal θ > max(β,ω) such that for every real z of V,

\[
 (L,\in,z)\models\varphi(U,\beta)
 \quad\Longleftrightarrow\quad
 (L_\theta,\in,z)\models\varphi(U,\beta).
\]

**Proof.** Rewrite φ using Boolean operations and existential quantification, treating universal quantifiers by negation. For a fixed real z, semantic truth of each of the finitely many subformulas in (L,∈,z), with a finite tuple of assigned arguments from L, is a definable predicate of V: relativize the individual quantifiers to the definable class L and replace occurrences of U(t) by t∈z. This reasoning concerns only the fixed finite formula and does not require a truth predicate for the proper class L.

For an ordinal δ, consider in V all triples consisting of an actual V-real z, an existential subformula ∃v ψ of φ, and a tuple of values in L_δ for its free variables other than v. Include β among available parameters by choosing δ>β. The triples form a set. Whenever the indicated existential subformula is true in (L,∈,z), let ρ be the least ordinal such that a witness lies in L_ρ. Existence of ρ and its definability follow from the fixed formula and constructibility hierarchy. Replacement applied to this set of triples bounds all such ρ strictly below a suitable ordinal δ'>δ. Carry out this operation starting above max(β,ω), and repeat ω times, obtaining strictly increasing δ_i. Let θ be their supremum. Every finite tuple in L_θ lies in some L_{δ_i}, so every true existential subformula with such parameters, for every z∈P(ω)^V, has a witness in L_θ. Induction over the subformulas gives truth equivalence between the full and restricted structures simultaneously. Atomic membership and predicate evaluations agree because the domain is transitive and z remains the same predicate, with all its possible arguments in ω⊆L_θ. □

Crucially, the reflection bound may be found with reference to V, rather than L. Its being an ordinal is sufficient: every ordinal is in L. The construction below uses only the chosen θ, β, and the finite syntax, not the V-computed witnessing functions.

## 3. Finite-depth Boolean compression in L

**Lemma 2.** Let θ and β be as in Lemma 1. There exists a finite-depth Boolean expression A, constructed inside L using only truth constants and variables p_n (n∈ω), with conjunctions/disjunctions of sets of expressions and negations, such that for every real z of V, the truth value A[z] of A under p_n ↔ n∈z equals the truth value of (L_θ,∈,z) satisfying φ.

Furthermore there is a finite k for which all the data needed to evaluate A can be encoded in L by a set of size at most beth_k^L(ω) as computed by L; no bound on θ is required.

**Proof.** Work in L. For each subformula of φ and each tuple of values in the actual set L_θ, produce its expression by recursion on the syntax (a finite recursion on finitely many levels, each involving set-many tuples). A membership or equality atom with assigned values becomes the appropriate truth constant, using actual membership/equality. An atom U(t) becomes p_n if the assigned value of t is n∈ω; otherwise it becomes false, as the predicate is a subset of ω. Negations and binary connectives correspond to their Boolean versions. An existentially quantified formula becomes a disjunction of the expressions of its immediate constituent as the quantified variable ranges over L_θ. A universal quantifier can be treated analogously, or via negation. The ordinal parameter β is simply assigned its value. This is a construction on sets in L. It does not evaluate the truth of U(n) there: p_n remains a formal variable.

The key compression is to make the collections of Boolean operands **sets of expression types**, not sequences of occurrences. Let F_0 consist of the truth constants and p_n for all n∈ω, with distinct tags. Given F_i, let

\[
 F_{i+1}=F_i\ \cup\
 \{(\mathsf{not},B):B\in F_i\}\ \cup\
 \{(\mathsf{and},S),(\mathsf{or},S): S\in\mathcal P(F_i)^L\}.
\]

Use ordinary disjoint tags to avoid mixing the atoms/operations. Empty conjunctions/disjunctions are allowed. For a binary connective use the set of its two operands. Repeated operands in a conjunction/disjunction have no effect on its truth value, so replacing the occurrence list by the set of compressed constituent expressions is truth-preserving for every real, including those not belonging to L. Induction on formula depth now produces a root expression A∈F_k for some finite k depending only on the syntax of φ. The construction of the root by Replacement in L does not need the input z. Evaluation by finite recursion with external z is well-defined and induction gives the stated equivalence.

Inside L, |F_0|=ℵ_0, and if |F_i|=λ is infinite, then |F_{i+1}|≤2^λ. Hence |F_k|^L≤beth_k^L(ω). Every constituent of a node in F_k is itself in F_k because cumulative levels were used. Its least such level strictly decreases along every immediate-subexpression edge. Thus we can code all needed data by a labelled directed acyclic expression graph with node set F_k, child relation given by the operand sets and distinguished root A, with each atom tagged by the corresponding n. This data is in L and its cardinality, including edges, is ≤beth_k^L(ω). The full transitive closure of the displayed tagged expressions is likewise bounded by a finite L-beth; the graph encoding avoids any dependence on how large the original quantified domain L_θ is. □

## 4. The generic collapses and absolute existence

Fix an infinite cardinal κ of L with κ≥beth_k^L(ω), for example κ=beth_{k+1}^L(ω). Use the forcing P=Coll(ω,κ)^L of finite partial maps from ω to κ, ordered by extension. Its generic union is a surjection from ω to κ. For the product P×P, |P×P|^L=κ and the family of all dense subsets of this product that belong to L has L-size at most (2^κ)^L. Both bounds are countable in V by hypothesis. We may therefore enumerate *all* the constructible dense sets of P×P in V and recursively choose conditions with increasing strength meeting each of them. This gives a product-generic filter in V, with projections G and H. Both are L-generic and mutually generic over L. Both L[G] and L[H] are thus transitive inner models of V satisfying ZFC, with all ordinals.

For clarity, if κ=beth_{k+1}^L(ω), the constructible dense-set family is countable because κ^+≤beth_{k+2}^L(ω) and (2^κ)^L=beth_{k+2}^L(ω) itself is countable in V. We need the countability of the family of dense sets, not just that of the forcing.

Since both extensions have a countable F_k, each of L[G] and L[H] has a real code for the same expression graph and its atom labels, child relation, and root. (Choose any enumeration of F_k in that extension.) The graph is fixed from L; enumeration does not change its finite-depth evaluation. In either extension M, the graph produces an arithmetically definable condition on two real variables: a candidate z⊆ω and a truth-value assignment t⊆ω to the enumerated nodes. At each atomic node labelled n, require its value to agree with n∈z; at a constant node require the stated value. At a negation node flip its child's truth value; at a conjunction node its bit is 1 iff every child bit is 1, and at a disjunction node iff some child bit is 1. Require the root bit to be 1. All these requirements quantify only over node numbers, i.e. natural numbers. Existence and uniqueness of an assignment for every candidate z (without the root requirement) follows by finite induction on the levels of the graph, in both M and V.

Thus nonemptiness of the accepting set for A is a Σ^1_1 statement with real code in M: ∃z∃t R(z,t,code), with R arithmetic. Equivalently this is nonemptiness of the finite-depth Borel set given by the expression. Its truth is absolute between M and V: the standard reduction of a Σ^1_1 statement to existence of an infinite branch in a tree on ω gives a tree belonging to M; if M sees that tree is well-founded, it supplies an ordinal ranking which remains a ranking in V. Conversely a branch in M belongs to V. Individual evaluations for a z∈M likewise agree by finite recursion, or arithmetical absoluteness of the assignment.

If A accepts exactly x among V-reals, it is nonempty in V. Hence by absolute nonemptiness it accepts some x_M∈M. By agreement of evaluations and uniqueness in V, x_M=x. Applying this separately gives x∈L[G]∩L[H]. This argument does not rely on the accepting property remaining unique in arbitrary additional forcing extensions, and does not assume any input real was constructible at the reflection stage.

For completeness, the real part of L[G]∩L[H] is exactly L∩P(ω). Indeed if x=τ^G=σ^H for L-names of reals, some product condition (p,q) in the actual generic forces equality of the two names. For each integer n, p must decide n∈τ: if two strengthenings of p forced opposing bits, strengthen q to decide the bit of σ(n), obtaining a product extension contradicting equality. The decided bits define x as an element of L by Separation using its forcing relation. We conclude x∈L, proving the theorem's first claim. □

## 5. Application to 0#

The classical Silver-indiscernibles theorem gives that if 0# exists, every uncountable cardinal of V is inaccessible in L. See, for example, T. Jech, *Set Theory*, 3rd millennium edition, [chapter 18, Corollaries 18.3 and 18.5](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/18-large_cardinals_and_L.pdf#page=3). In particular ω_1^V is inaccessible in L, which implies the finite-beth hypothesis. (Even the weaker hypothesis of all finite constructible beths being countable suffices.)

The real 0# is not in L. Its ordinary OTM-recognizability with ordinal parameter ω_1^V is [Merlin Carl, *The Lost Melody Phenomenon*, arXiv v5, Theorem 27, p.10](https://arxiv.org/pdf/1407.3624v5#page=10). CSW cites a version numbered Theorem 4.2 immediately before [Lemma 3.8](https://research-information.bris.ac.uk/ws/portalfiles/portal/139035019/Recognizable_sets_and_Woodin_cardinals_20171203_.pdf#page=11). No new recognizer is needed: this is exactly the distinction asked about.

Therefore in every model of ZFC + “0# exists,” 0# answers printed Q5.4 affirmatively, giving also a negative answer to the more specific question mentioned there about 0# itself. Indeed every real Turing-equivalent to 0# is nonconstructible since L is closed under Turing reduction, so none can be implicitly definable over L, answering the earlier arXiv Q3.23(2).

The theorem does **not** assert 0# is absent from the iterated implicitly constructible universe Imp, nor deny that it can be recovered from a set of a larger ordinal implicitly definable over L. Those are materially different constructions. CSW Theorem 3.12 is compatible with the result. In particular, we do not claim to disprove Hamkins–Leahy's announced positive inclusion 0#∈Imp; we answer only the directly stated question on implicit definition of the real itself and its Turing equivalents.

## 6. Countable-ordinal extension

Under 0# existence, the same argument also covers each ordinal α<ω₁^V: any subset of α directly implicitly definable over L is already constructible. Use variables p_ξ for ξ<α in Lemmas 1 and 2, with α and the implicit-definition parameters included in the reflected structures. Then the bound on the expression graph is a finite iterate of the L-power-set cardinal operation starting from max(ω,|α|^L), still below ω₁^V by its L-inaccessibility. Choose a collapse of a larger L-cardinal below ω₁^V whose L-power set is also countable in V. Each generic extension can enumerate both the graph and α, encode candidate subsets by reals using that enumeration, and apply the same analytic nonemptiness absoluteness. In each extension the decoded solution must be the unique original subset of α. The product-name intersection argument works for bits indexed by ξ<α just as for integers, so the unique solution lies in L. This strengthening does not claim anything about uncountable-ordinal predicates, and does not count as an additional source question.

## 7. Countably many solutions and a perfect set through a prescribed solution

**Countable code lemma.** Let α be a countable ordinal in V. Let A in L be a well-founded Boolean expression on variables indexed by α, with a set of nodes, child relation, labels and root. Assume only that the set of nodes is countable in V. Write

\[
 S^W(A)=\{z\subseteq\alpha: W\models A[z]=1\}
\]

for evaluation in a transitive universe W containing the data, with z ranging over W. If \(S^V(A)\) is at most countable in V, then \(S^V(A)=S^L(A)\). In particular the entire family belongs to L. The lemma allows arbitrary well-founded depth. A rank function for the child relation in L stays a rank function in any outer universe.

**Proof.** When the data and α can be enumerated, acceptance is analytic in real codes for them. Use a real for the input bits and a real for a truth assignment satisfying the local equations of §4. Well-founded recursion supplies the unique assignment for each input. For finite coordinate sets the assertion is immediate. For infinite countable α one can use a bijection from ω, and the same argument works with any two enumerations by translating the bits of the decoded subset.

We use two elementary facts about this analytic presentation.

1. If an enumeration of an at most countable family B is given, existence of an accepted input outside B is still analytic in the codes. Inequality with each of the enumerated inputs is an arithmetic requirement. For an empty list omit that requirement. The tree ranking argument in §4 makes this existence statement absolute between inner and outer universes sharing the codes.
2. If a universe with these codes sees uncountably many accepted inputs, it has a binary splitting system in an analytic witness tree whose two children have incompatible **input** prefixes. Indeed use a tree on pairs of finite sequences with projection the accepted inputs. Starting at a node with uncountable projection, find two incompatible extensions of the input prefix each carrying uncountably many inputs. Otherwise there is at most one path through the prefixes with uncountable sections, and off it only countably many countable sections. For each chosen input extension one of the countably many corresponding witness extensions still has uncountable projection. Continue recursively, increasing lengths. The resulting system in any outer universe maps every binary sequence there to a branch of the same witness tree, continuously and injectively on the input coordinates. Thus the outer universe also sees uncountably many inputs. This argument uses the usual uniform tree representation of an arithmetic condition with real witnesses, so every branch still certifies acceptance.

Work in a product forcing extension \(V[G,H]\), using two copies of \(\mathrm{Coll}(\omega,\kappa)^L\) for an infinite L-cardinal κ bounding both the node count and \(|\alpha|^L\) in L. The generic pair over V is also a product-generic pair over L. Apply fact 1 using codes **already in V**, including an enumeration of \(S^V(A)\). No accepted input outside this list appears in the extension. Every old input retains its evaluation. In particular the accepted set is still countable there.

In each \(M=L[G],L[H]\) take that model's own enumerations of the nodes and coordinates. If M thought there were uncountably many accepted inputs, fact 2 would contradict countability in \(V[G,H]\). Thus M has its own countable list of all its accepted inputs. Fact 1 applied to this list shows that every solution in \(V[G,H]\) is already in M. The two lists need not agree in order, and no enumeration from V is assumed to belong to M.

Every original solution therefore belongs to both L-extensions. Apply the product-name argument of §4 coordinate by coordinate to obtain membership in L. The evaluations of A on constructible subsets agree by well-founded recursion, so Separation in L gives the asserted equality of families. This use of forcing only concerns the fixed expression A. No reflection statement about predicates newly added by the forcing is needed. □

**Corollary.** Put \(\kappa_0=\max(\aleph_0,|\alpha|^L)\) and \(\kappa_{n+1}=(2^{\kappa_n})^L\). Suppose all these cardinals are countable in V. For a fixed first-order formula with ordinal parameters put

\[
 S=\{z\subseteq\alpha:(L,\in,z)\models\varphi\}.
\]

If S is at most countable then it belongs to L and consists entirely of constructible sets. Moreover, **each nonconstructible member of S lies in a perfect subset of S consisting entirely of nonconstructible members**, in the product topology of \(2^\alpha\). This applies to every countable α when 0# exists. In particular even finitely many possible external predicates cannot include 0# under this definition.

Indeed Lemmas 1 and 2, with the change of coordinates of §6, produce one A in L countable in V with \(S=S^V(A)\). This proves the countable case. If \(x\in S\setminus L\), every basic open neighbourhood of x cuts out an uncountable subset of S. Otherwise apply the countable code lemma after conjoining the finitely many specified literals, which are constructible even when x is not. In V enumerate α without repetition. For each n consider the inputs first differing from x at coordinate n of this enumeration. Infinitely many of these pairwise disjoint clopen sets have uncountable intersection with S, since otherwise a sufficiently long prefix of x would cut out only countably many solutions. Remove \(\mathcal P(\alpha)^L\), which is countable in V by hypothesis. In each of the indicated sets the remaining solutions form an uncountable analytic set by fact 1. Fact 2 gives a compact perfect subset of each by continuous injection from Cantor space. Their union together with x is closed, since the clopen sets converge to x, and has no isolated points. This proves the assertion.

### Scope of the adjacent question about arbitrary nonconstructible reals

The same paragraph of Hamkins–Leahy also asks whether a nonconstructible real can ever be implicitly definable over L. A standard forcing example explains why the countability hypothesis matters. Use [Jensen's forcing](https://doi.org/10.1016/S0049-237X(08)71934-7) J of perfect trees in L. The unique-generic theorem and the real/filter correspondence are recalled in [Friedman–Gitman–Kanovei, pp. 3–4](https://arxiv.org/pdf/1808.04732v2#page=3). J can be named by its ordinal index in L. With a real predicate z, abbreviate by \(G_z(T)\) the assertion that \(T\in J\) and every finite initial segment of the characteristic function of z belongs to T. Require that this predicate describes a filter on J meeting every dense subset of J in L. This is a first-order condition over L. Write out the filter axioms with \(G_z(T)\) at each occurrence of membership in the filter, without quantifying over a filter as an element of L.

Any solution is the real of that generic filter, because trees with a stem of length at least n are dense for every n. Conversely the real of a generic filter recovers the filter by the cited correspondence. In a single J-extension of L there is exactly one such real, and it is nonconstructible. In the finite-support product of ω copies the same condition has exactly the coordinate reals as solutions by [Kanovei–Lyubetsky, as proved in Friedman–Gitman–Kanovei, Theorem 3.2](https://arxiv.org/pdf/1808.04732v2#page=9). Distinct coordinates can be forced into incompatible basic open sets by restricting the two perfect trees, and each coordinate avoids every ground-model real by the same restriction argument. Thus the second example gives countably infinitely many nonconstructible solutions. These are applications of existing genericity theorems. By the countable code lemma, an expression in L defining either of these two families must have uncountably many nodes in the corresponding extension.

## 8. The least domain for prescribing an initial segment

Here one can be precise about the distinction from CSW Theorem 3.12. A longer predicate can have the real itself as its first bits. There is a sharp change at the first uncountable ordinal, even if one allows many possible completions of these bits.

**Theorem.** Suppose \(s=0^\#\) exists and put \(\kappa=\omega_1^V\). Let \(\alpha<\kappa\) and \(y\subseteq\alpha\) with \(y\in L[s]\setminus L\). Then \(\kappa\) is the least ordinal \(\delta\ge\alpha\) for which there is a first-order condition over \(L\), with an ordinal parameter, having a unique solution \(U\subseteq\delta\) and satisfying \(U\cap\alpha=y\). The same minimum holds if one only asks that

\[
 \{U\cap\alpha:U\subseteq\delta,\ (L,\in,U)\models\varphi(U,\beta)\}
\]

be at most countable and contain \(y\). There is then no restriction on the number of completions of any one trace. In particular the minimum is \(\omega_1^V\) for the *literal first \(\omega\) bits* of \(0^\#\).

### The projection argument

Assume \(\delta<\kappa\). As in §§2–3 and 6, fix one expression graph in \(L\) which is countable in \(V\) and accepts exactly the required \(U\)'s in \(V\). Keep the graph fixed in what follows. With enumerations of the graph and coordinates, the set of traces is analytic. Given the trace, existentially supply all the bits of \(U\) and the truth assignment and check the local equations, the root and the trace requirement. The last check is arithmetic using the enumerations, with the inclusion of the first \(\alpha\) coordinates coded along with them.

Apply both facts of §7 to this presentation, splitting on **trace** prefixes. More explicitly, take the same product collapse over \(V\). An enumeration in \(V\) of the countably many traces still exhausts them in the extension, because a trace outside that enumeration would have an analytic witness. Each of the two inner collapse extensions of \(L\) has its own enumerations of the fixed data. Uncountably many traces there would yield a binary splitting system on traces and hence uncountably many in the common outer extension. Each inner model therefore has a countable list, exhaustive in the common extension by the same analytic argument. The product-name intersection applied just to the \(\alpha\) bits places every trace in \(L\). To place the family itself in \(L\), we can avoid making any assumption about where completions exist.

In each inner collapse extension the family as a set of subsets of \(\alpha\) is the same set, since the enumerations exhaust the same traces. We have already shown that every member belongs to the ground set \(\mathcal P(\alpha)^L\). For each element of that ground set the first coordinate of a condition forcing equality of the two names for the family must decide membership, exactly as in §4. Separation in \(L\) gives the whole family. This reasoning does not assume the projection is Borel.

There is also a local perfect-set conclusion. If one solution \(U_*\) has nonconstructible trace \(y_*\), there is a perfect set of nonconstructible traces through \(y_*\) and a continuous choice of solutions on it taking \(y_*\) to \(U_*\). Indeed, in any basic neighbourhood of \(U_*\) the family of traces is uncountable by the same argument with finitely many constructible literals. Enumerate both coordinate sets in \(V\). At step \(n\), restrict the solution to agree with \(U_*\) on its first \(n\) coordinates, and its trace to agree with \(y_*\) on an initial block of length at least \(n\) and extending past all earlier first differences. Of the countably many clopen strips given by the first difference from \(y_*\), one still has uncountably many traces. Exclude the countably many constructible traces, using \(\kappa\)'s inaccessibility in \(L\). Fact 2 of §7 applied to the remaining analytic presentation gives a continuous injection of Cantor space on traces together with continuous solution witnesses. The injection is a homeomorphism onto its image by compactness. Take the union of these compact perfect images and the point \(y_*\). The strips are disjoint and converge to \(y_*\), and the witnesses converge to \(U_*\) by the first restriction. This gives the asserted perfect set and section.

### A unique predicate at the boundary

Use the classical facts on Silver indiscernibles in [Jech, (18.4), Lemma 18.16 and the paragraph following it](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/18-large_cardinals_and_L.pdf#page=10). There is exactly one club \(I\subseteq\kappa\) of order indiscernibles for \((L_\kappa,\in)\) generating that structure, and its theory on increasing tuples is \(s\) in the usual formula coding. For uniqueness, two such clubs intersect in a club in \(V\). Hence they give the same truth values on all increasing finite tuples. The order isomorphism between them extends to an isomorphism of their definable hulls by evaluating the same definitions. This is well-defined by considering the merged finite tuple of parameters in any two definitions. Both hulls are \(L_\kappa\), whose only automorphism is the identity.

These are legitimate first-order tests over \(L\) with an external predicate for \(I\). Test closure at every limit ordinal below \(\kappa\) and unboundedness by ordinal quantifiers. Quantify over formula codes and finite increasing tuples of ordinals below \(\kappa\), testing membership of their entries in the predicate. Use satisfaction for the **set** \(L_\kappa\) to check indiscernibility and to require that every element be uniquely defined from some such tuple. All finite tuples are in \(L\). The parameter is the ordinal \(\kappa\), with no requirement that it be the first uncountable ordinal of \(L\).

Already for \(y=s\) one can simply use \(U\cap\omega\) for the theory and put \(\omega+\xi\in U\) exactly for \(\xi\in I\). These latter sites range bijectively over \([\omega,\kappa)\). For each formula bit require the truth value on an increasing tuple from the decoded club, using the fixed syntactic convention and setting noncodes to zero. The existence and uniqueness just proved apply to the entire predicate.

### All countable initial segments from the sharp extension

We detail the bounded coding for general \(y\). Compare the hierarchy coding in [CSW Theorem 3.12, pp. 10–11](https://research-information.bris.ac.uk/ws/portalfiles/portal/139035019/Recognizable_sets_and_Woodin_cardinals_20171203_.pdf#page=11). We use term names to keep the domain equal to \(\kappa\).

First \(y\in L_\kappa[s]\). In \(L[s]\), take an elementary hull of size less than \(\kappa\) in a sufficiently high limit level with its predicate for \(s\), including \(y\), all ordinals below \(\alpha\) and all natural numbers individually. The hull can have this size since \(\kappa\) is still an uncountable cardinal there. Its collapse fixes \(y\) and the predicate on the natural numbers. By [relativized condensation, Jech Lemma 13.24](https://fa.ewi.tudelft.nl/~hart/37/onderwijs/set_theory/Jech/13-constructible_sets.pdf#page=19) it collapses to a level below \(\kappa\).

In \(L\) form a set \(D\) of formal names with stages \(\eta<\kappa\). At stage \(\eta\) take all triples \(d=(\eta,\psi,\bar t)\) with \(\bar t\) a finite tuple of earlier names and \(\psi(v,\bar w)\) a formula of the membership language with one unary predicate. Its intended value is the subset of \(L_\eta[s]\) defined by this formula from the values of \(\bar t\), with predicate \(s\). Names through stage \(\eta\) cover \(L_{\eta+1}[s]\) by induction. Each name is a finite tree labelled by ordinals below \(\kappa\) and symbols from a countable alphabet. Thus \(|D|^L=\kappa\). The name \(o_\xi\) given by the ordinal test at stage \(\xi\) has value \(\xi\), since \(L_\xi[s]\cap\mathrm{Ord}=\xi\).

Along with the club and the real \(s\) require tables \(E,M\) for equality and membership of values, and satisfaction tables for each earlier domain \(D_{<\eta}\). Here are the local requirements in their order of determination.

1. From \(E,M\) on earlier names compute satisfaction at \(\eta\) by the Tarski clauses, using \(E\) for equality and \(M\) for membership. Interpret the unary predicate on a name \(t\) by \(\exists n\in\omega\,(n<\eta\land n\in s\land E(t,o_n))\). Quantifiers range over earlier names. These clauses also specify the empty-domain evaluation at zero.
2. For \(u\) earlier and \(d\) through stage \(\eta\), let \(B(d,u)\) abbreviate \(M(u,d)\) for old \(d\), and the satisfaction test \(\psi(u,\bar t)\) at \(\eta\) for a new \(d=(\eta,\psi,\bar t)\).
3. For pairs \(d,e\) through this stage with at least one name new, require
   \[
   \begin{aligned}
   E(d,e)&\longleftrightarrow
       \forall u\in D_{<\eta}\ (B(d,u)\leftrightarrow B(e,u)),\\
   M(d,e)&\longleftrightarrow
       \exists u\in D_{<\eta}\ (E(d,u)\land B(e,u)).
   \end{aligned}
   \]
   Both values are subsets of the transitive level \(L_\eta[s]\), so all their possible elements have earlier names.

External recursion gives existence of the stipulated tables. Induction first on stages and then, for satisfaction, on finite syntax gives uniqueness and correctness. Repeated names for one value cause no ambiguity. The checks use only quantification over the names, ordinals, syntax and finite assignments in \(L\). The displayed tables are read as predicates from the proposed solution, with no quantification in \(L\) over an external table.

Choose one name \(t\in D\) with value \(y\). This finite syntactic object is in \(L\), even though its value is not. Use the canonical constructible well-order to code \((\kappa,\alpha,t)\) by a single ordinal. All sites for the tagged data above form a set in \(L\) of size \(\kappa\) there. Fix the constructibly least bijection with \([\alpha,\kappa)\), using just the indicated parameters. Require \(U\) at these sites to satisfy the club, theory and table clauses, with any unused entries set to zero. On the remaining sites \(\xi<\alpha\) require \(U(\xi)\leftrightarrow M(o_\xi,t)\). This is one first-order condition with exactly one solution and with precisely the desired initial segment. Padding by zeros gives all larger domains. For constructible \(y\), the ordinal-index argument of §1 already works at \(\alpha\). This proves the theorem. □

## 9. Sources, prior-answer search, and significance

[CSW v1 Lemma 3.22, proof of (iv) ⇒ (v), p.11](https://arxiv.org/pdf/1512.06101v1#page=11) notes the finite depth of the translation. Its equivalences concern constructibility from suitable witnesses. See also [Schlicht's 2020 slides, p.9](https://philippschlicht.github.io/slides/2020_New_York.pdf#page=9), which list the direct 0# question as open. [CSW Lemma 3.3, pp.8–9](https://research-information.bris.ac.uk/ws/portalfiles/portal/139035019/Recognizable_sets_and_Woodin_cardinals_20171203_.pdf#page=9) already uses two mutually generic collapses and their intersection for recognition with a countable ordinal parameter. Here the ordinal parameter of the implicit definition need not be countable. Compressing the finite-depth expression in L bounds its size independently of that parameter. The proof in §4 places both generics inside V. Section 7 uses a fixed countable code in V and compares enumerations across outer and inner models to treat the whole family of solutions.

The original paper (accepted manuscript vs earlier numbering) and Hamkins–Leahy text were checked; searches for “implicitly definable over L” + “0 sharp/0#/recognizable”, CSW source title + “Question 5.4”, “Question 3.23”, “finite depth”, “collapse”, “beth”, and authors, including indexed arXiv, MathOverflow and site-restricted Hexagon and World Research State results, revealed no matching prior proof. The repository Infinilux/xiaoti-kuangzuo's current search index at 95086bc showed CSW Q5.2, Q5.5, the question following Lemma 3.17 and Q5.6 treatments, but no matching Q5.4 treatment. An independent auditor additionally checked Hexagon's own search for ‘implicitly definable’, ‘implicit definability’, ‘recognizable sets’, and ‘Woodin recognizability’, with no matches. Fresh project main dd4685b was checked for the exact question and relevant terms; other recognizability results are distinct. These are bounded searches, not a guarantee of priority. No claim of external peer review or formal verification.

Suggested importance 4.4/5 under a conservative research rubric: the result distinguishes two general, previously conjecturally interchangeable mechanisms of transfinite definability on the central object 0#, and strengthens this to the full classification of implicitly definable reals under the finite-beth assumption. It is a precise longstanding published question, but not a major large-cardinal consistency or determinacy breakthrough.
