# No nonconstructible real is implicitly definable over L when its finite beth hierarchy is countable

**Complete candidate paper proof, independently checked internally. No external peer review or Lean verification is claimed.**

## Abstract

Carl, Schlicht and Welch asked whether the class of ordinarily OTM-recognizable sets of ordinals can properly contain the sets implicitly definable over L, highlighting the earlier question of Hamkins and Leahy concerning 0#. We prove that if every finite L-beth of omega is countable in V, then every real implicitly definable over L belongs to L. In particular, if 0# exists, it is ordinarily recognizable but not implicitly definable over L. The proof uses simultaneous reflection of the fixed first-order formula with every possible real predicate, compression of the resulting infinitary Boolean expression entirely in L, and two mutually generic collapses of its finite-depth syntax inside V. In either collapse extension, nonemptiness becomes absolute as a countable Borel problem.

## 1. Source, definitions and exact claim

M. Carl, P. Schlicht and P. Welch, *Recognizable sets and Woodin cardinals: computation beyond the constructible universe*, Ann. Pure Appl. Logic 169 (2018), 312–332, [DOI 10.1016/j.apal.2017.12.007](https://doi.org/10.1016/j.apal.2017.12.007). See the [accepted manuscript, Definition 3.11, p.10](https://research-information.bris.ac.uk/ws/portalfiles/portal/139035019/Recognizable_sets_and_Woodin_cardinals_20171203_.pdf#page=11) and [Question 5.4, p.19](https://research-information.bris.ac.uk/ws/portalfiles/portal/139035019/Recognizable_sets_and_Woodin_cardinals_20171203_.pdf#page=20). J. D. Hamkins and C. Leahy, *Algebraicity and implicit definability in set theory*, Notre Dame J. Formal Logic 57 (2016), 431–439, [arXiv:1305.5953v2, paragraph immediately after Corollary 8, p.9](https://arxiv.org/pdf/1305.5953v2#page=9), explicitly ask about 0# as a subset of the natural numbers, separately from their later question concerning membership in Imp.

The latter (CSW printed Q5.4) asks for consistency of a recognizable set of ordinals which fails to be implicitly definable over L. It cites the earlier question whether 0# itself is implicitly definable over L. In [arXiv:1512.06101v1, Question 3.23(1)–(2), pp.11–12](https://arxiv.org/pdf/1512.06101v1#page=12), the corresponding second question explicitly permits any real Turing-equivalent to 0#. This is not the numbering of v1 Question 5.4.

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

The real 0# is not in L. However the source paper explicitly recalls its ordinary OTM-recognizability with ordinal parameter ω_1^V from Merlin Carl, *The lost melody phenomenon*, Theorem 4.2 (2013); see CSW [§3.2 and Lemma 3.8](https://research-information.bris.ac.uk/ws/portalfiles/portal/139035019/Recognizable_sets_and_Woodin_cardinals_20171203_.pdf#page=11). No new recognizer is needed: this is exactly the distinction asked about.

Therefore in every model of ZFC + “0# exists,” 0# answers printed Q5.4 affirmatively, giving also a negative answer to the more specific question mentioned there about 0# itself. Indeed every real Turing-equivalent to 0# is nonconstructible since L is closed under Turing reduction, so none can be implicitly definable over L, answering the earlier arXiv Q3.23(2).

The theorem does **not** assert 0# is absent from the iterated implicitly constructible universe Imp, nor deny that it can be recovered from a set of a larger ordinal implicitly definable over L. Those are materially different constructions. CSW Theorem 3.12 is compatible with the result. In particular, we do not claim to disprove Hamkins–Leahy's announced positive inclusion 0#∈Imp; we answer only the directly stated question on implicit definition of the real itself and its Turing equivalents.

## 6. Countable-ordinal extension

Under 0# existence, the same argument also covers each ordinal α<ω₁^V: any subset of α directly implicitly definable over L is already constructible. Use variables p_ξ for ξ<α in Lemmas 1 and 2, with α and the implicit-definition parameters included in the reflected structures. Then the bound on the expression graph is a finite iterate of the L-power-set cardinal operation starting from max(ω,|α|^L), still below ω₁^V by its L-inaccessibility. Choose a collapse of a larger L-cardinal below ω₁^V whose L-power set is also countable in V. Each generic extension can enumerate both the graph and α, encode candidate subsets by reals using that enumeration, and apply the same analytic nonemptiness absoluteness. In each extension the decoded solution must be the unique original subset of α. The product-name intersection argument works for bits indexed by ξ<α just as for integers, so the unique solution lies in L. This strengthening does not claim anything about uncountable-ordinal predicates, and does not count as an additional source question.

## 7. Sources, prior-answer search, and significance

The proof credits CSW's equivalence with finite-depth infinitary expressions; see the explicit finite-depth translation in [arXiv:1512.06101v1 Lemma 3.22, p.11](https://arxiv.org/pdf/1512.06101v1#page=11) and Philipp Schlicht's [2020 slides, p.9](https://philippschlicht.github.io/slides/2020_New_York.pdf#page=9). The latter still reports the direct 0# question as open. The new point of the present argument is the compression in L to finite-beth size, making available two collapses *inside V* and absolute nonemptiness in both. Silver-indiscernible cardinal arithmetic, analytic absoluteness, and the product-extension intersection are standard cited ingredients, not new results.

The original paper (accepted manuscript vs earlier numbering) and Hamkins–Leahy text were checked; searches for “implicitly definable over L” + “0 sharp/0#/recognizable”, CSW source title + “Question 5.4”, “Question 3.23”, “finite depth”, “collapse”, “beth”, and authors, including indexed arXiv, MathOverflow and site-restricted Hexagon and World Research State results, revealed no matching prior proof. The repository Infinilux/xiaoti-kuangzuo's current search index at 95086bc showed CSW Q5.2, Q5.5, the question following Lemma 3.17 and Q5.6 treatments, but no matching Q5.4 treatment. An independent auditor additionally checked Hexagon's own search for ‘implicitly definable’, ‘implicit definability’, ‘recognizable sets’, and ‘Woodin recognizability’, with no matches. Fresh project main dd4685b was checked for the exact question and relevant terms; other recognizability results are distinct. These are bounded searches, not a guarantee of priority. No claim of external peer review or formal verification.

Suggested importance 4.4/5 under a conservative research rubric: the result distinguishes two general, previously conjecturally interchangeable mechanisms of transfinite definability on the central object 0#, and strengthens this to the full classification of implicitly definable reals under the finite-beth assumption. It is a precise longstanding published question, but not a major large-cardinal consistency or determinacy breakthrough. 

