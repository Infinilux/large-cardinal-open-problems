# A rank-local logical compactness characterization of weakly critical cardinals in ZF

**Source problem.** The University of Leeds workshop *Choiceless Elementary Embeddings of Sets: Problems*, v. 5, 11 September 2022, [Problem 1, p. 1](https://karagila.org/cheese/problems.pdf#page=1), asks for appropriate tree-property and compactness-theorem characterizations of weakly critical cardinals without Choice. Its final, independently stated question asks for a compactness theorem for an appropriate logic. We answer this **logical-compactness branch**; we do not claim the purely combinatorial tree characterization, Problem 3, or the ultrafilter question 5. We use the definitions and extension property of Hayut–Karagila, [*Critical cardinals*, §3.1, Definition 3.1 and Propositions 3.2–3.3](https://arxiv.org/pdf/1805.02533#page=8), Israel J. Math. 236 (2020), 449–472, also restated in their [*Small measurable cardinals*, Definition 2.8 and Proposition 2.9](https://doi.org/10.1007/s00153-026-01006-6), Arch. Math. Logic 65 (2026), 465–475.

## 1. The logical principle

Throughout, work in ZF. A strongly inaccessible cardinal here has the choiceless sense of Hayut–Karagila Proposition 3.3 and their 2026 terminology: an uncountable cardinal κ such that every function from a set in V_κ to κ has bounded image. Equivalently, V_κ satisfies second-order ZF. In particular κ is regular and limit, V_κ satisfies ZF, and all finite/ω-block coding margins below κ remain below κ. This is a necessary condition for weak criticality by Hayut–Karagila Proposition 3.3.

Use infinitary logic with finite-arity vocabulary, finite tuples of free variables, potentially nonwellorderable set-sized conjunctions/disjunctions, individual quantifiers, and the genuine well-foundedness quantifier \(Q_{\mathrm{WF}}xy\,\varphi(x,y)\). Its assertion is that the indicated relation on the carrier is well-founded in the ZF sense (every nonempty subset has a minimal element). We use hereditarily rank-coded syntax: relation/function/constant symbols carry arbitrary set tags; all occurrences, subformula lists and Boolean indexing sets are actual sets in their formula codes. One may use the rank-indexed logic \(L_{V_\kappa,\omega}(Q_{\mathrm{WF}})\), whose Boolean arity sets are equipotent to an element of V_κ, and consider sentences whose full codes belong to V_κ. No wellorderability restriction is imposed on the arity sets or the vocabulary. Ordinary first-order formulas and sentences asserting well-foundedness of a named binary relation are included. Any fixed standard finite-tag coding with constituent codes contained in the transitive closure of the whole code works.

**Rank-local compactness at κ.** For every set T⊆V_κ of such sentences in a joint vocabulary, suppose for every α<κ there is a structure whose full code belongs to V_κ and which satisfies T∩V_α in the sub-vocabulary actually occurring there. Then T has a (set-sized, standard-semantics) model, with no rank bound on the final model.

This is equivalently an invariant vocabulary formulation: allow an arbitrary set-sized vocabulary together with an injective tagging of its used symbols into V_κ preserving their types, such that the transported sentence codes lie in V_κ. Require the local-model condition on the transported rank fragments, up to isomorphism of carriers, and conclude satisfiability in the original vocabulary. Quantify over every such tagging; inverse symbol renaming transfers models, and a further arbitrary vocabulary renaming transports the tagging itself. Thus the use of rank codes is not a restriction on accidental symbol names. The underlying syntax and semantics of the logic have the usual reduct and renaming invariance. The use of bounded-rank fragments rather than fragments of small well-orderable cardinality, and the V_κ bound on local models, are explicit parts of the property. We do not claim a compactness theorem for arbitrary vocabularies/theory codes or arbitrary-rank local models. The full theory T may have a nonwellorderable set of sentences and symbols. For the result, no choice of local models as a κ-sequence is stipulated.

**Theorem.** In ZF a cardinal κ is weakly critical iff it is strongly inaccessible and has rank-local compactness in the above logic. This is a semantic local-to-global compactness property with no mention of elementary embeddings or rank end-extensions in its hypotheses.

## 2. Two elementary absoluteness observations

1. **Satisfaction.** A transitive set model of ZF correctly interprets any such well-founded infinitary formula code and structure it contains, including (Q_{\mathrm{WF}}). Finite assignments, relational interpretations and the children of every syntax node computed in the model are the actual ones; truth at Boolean and individual-quantifier nodes is therefore absolute once the child truth is. For a relation on a set, internal well-foundedness supplies an ordinal ranking function by well-founded recursion; that map is a genuine ranking and proves external well-foundedness. Internal non-well-foundedness supplies an actual nonempty subset without a minimal element, again an absolute certificate. Recursion on the actual well-founded syntax proves truth absoluteness. A model cannot mistakenly accept an externally ill-founded syntax tree, by the same ranking argument. All needed satisfaction relations for set syntax/structures exist in ZF by set recursion.

2. **A fixed rank structure has small elementary subranks.** For every A⊆V_κ and ξ<κ, there is β with ξ<β<κ such that \((V_\beta,\in,A\cap V_\beta)\prec(V_\kappa,\in,A)\). This concerns elementarity in one *set structure*, not class truth. Choose γ_0>ξ+ω below κ. Given γ_n, consider every ordinary first-order existential formula and tuple of parameters from V_{γ_n} for which a witness exists in the fixed set structure. Associate to it the least rank of a witness plus one. These least ordinals exist by well-ordering of the ordinals, without selecting witnesses. The set of all requests is a subset of a rank V_{γ_n+ω} below κ (using routine finite tuple/formula coding); Replacement and strong inaccessibility bound the resulting ordinals below κ. Choose γ_{n+1}<κ larger than γ_n and this bound. For β=sup_n γ_n, regularity gives β<κ and the Tarski–Vaught test gives the desired elementarity. Both the bounds and the recursion are definable; no dependent choice or ordinary Löwenheim–Skolem theorem is invoked.

## 3. Weak criticality implies compactness

Hayut–Karagila Proposition 3.2 gives, for the predicate T⊆V_κ itself, a proper transitive elementary end-extension

\[
(V_\kappa,\in,T)\prec (W,\in,B).
\]

Since V_κ satisfies ZF, W does too. In fact V_κ satisfies Separation and Replacement in the language expanded by T: Separation is by ordinary ambient separation and rank closure, and the rank map on the functional outputs of any such Replacement request is bounded in κ by strong inaccessibility. Elementarity transfers these instances to W with predicate B. The rank hierarchy in a transitive set model of ZF is computed correctly up through every rank already contained in it. Since W is a proper transitive end-extension of V_κ, it has an element of rank at least κ and thus has the ordinal κ as an element (its rank map is absolute); it contains V_κ as its own set rank at κ. The interpreted predicate on that rank is exactly T.

In the expanded set structure on V_κ the following single ordinary first-order assertion is true: for every ordinal α there is a set-coded structure which satisfies every sentence code in its rank V_α picked out by the predicate. This is the assumed satisfiability of T∩V_α, using local model codes in V_κ. Internal satisfaction for those models is correct by §2. This assertion is first-order because the infinitary satisfaction predicate for set-coded syntax and structures is definable in ZF. Use the rank-independent syntax of genuine well-founded set formula codes for this internal assertion, evaluating any set-sized Boolean node; do **not** insert a parameter κ into its syntax-admissibility test, since κ is not an element of the source V_κ. The rank restriction is imposed externally on the original T, and every one of those particular codes has the same semantics under the rank-independent satisfaction predicate. It need not require the entire predicate T to be an element of V_κ: one separates the bounded rank. There is no need to encode a choice sequence of models.

By elementarity the same assertion holds in (W,∈,B). Apply it at the actual ordinal κ, which W contains. We obtain a structure in W satisfying every original sentence of T. By §2 this satisfaction is genuine in the universe. If the structure assigns extra symbols, discard them; the interpretation of the original vocabulary is a model of T. This proves rank-local compactness.

## 4. Compactness implies weak criticality

Assume strong inaccessibility and rank-local compactness, and let A⊆V_κ be arbitrary. Work with a binary relation E, unary predicate P, a constant c_a for every a∈V_κ (the symbol code contains a as its tag), and a new constant d. These are rank-coded finite-arity symbols. Define an infinitary formula δ_a(x) recursively on membership:

\[
\delta_a(x)=
\bigl(\forall y\,(yEx\rightarrow \bigvee_{b\in a}\delta_b(y))\bigr)
\ \wedge\
\bigwedge_{b\in a}\exists y\,(yEx\wedge\delta_b(y)).
\]

Variables can be renamed systematically to avoid capture. Empty conjunctions/disjunctions have their usual meaning. For every a∈V_κ this formula has a well-founded syntax code in V_κ: rank recursion builds its immediate family from all b∈a; coding a constructor takes only a fixed finite rank overhead. One may bound the construction by a finite/ω-block linear function of rank(a)+1, which remains below κ. Each Boolean family is a rank-bounded set and thus has an allowed rank-indexed arity, even when a is not wellorderable. There is no simultaneous selection of enumerations. In a well-founded extensional set relation with Mostowski collapse π, induction on rank(a) gives

\[
\delta_a(x)\quad\longleftrightarrow\quad \pi(x)=a.
\]

The universal clause excludes every predecessor other than those representing members of a; the second clause includes them all. Thus this genuinely names arbitrary low-rank sets rather than merely their ordinal codes.

Make the following set T of sentences:

* the **ordinary first-order** elementary diagram of \((V_\kappa,\in,A)\) in the constants c_a, using E,P for membership and the predicate;
* extensionality and the single (Q_{\mathrm{WF}}) sentence asserting that E is well-founded;
* δ_a(c_a) for every a∈V_κ;
* the first-order assertion that d is an ordinal (in the membership relation) and c_ξ E d for each ordinal ξ<κ.

All these sentences have codes in V_κ. The elementary diagram is a set because the original structure is a set and ordinary satisfaction exists there. Codes containing a named c_a contain the tag a in their transitive closures. Consequently a bounded-rank fragment T∩V_α uses only constants with tags of bounded rank below κ, in particular no ordinal tag ≥α (with the indicated direct tag coding).

Fix any α<κ. Apply §2 observation 2 to the fixed structure \((V_\kappa,\in,A)\) at ξ large enough to contain V_α and all the named tags, obtaining β>α+ω, β<κ, with elementary subrank V_β. Use the actual structure \((V_\beta,\in,A\cap V_\beta)\), interpreting each relevant named constant by its actual tag, and d by α (or any ordinal below β above all the required ordinal tags). This satisfies all diagram sentences in the fragment by elementarity, all relevant naming sentences by transitivity, and the well-foundedness/extensionality and d-constraints. Its reduct to the actually occurring symbols has a full structure code in V_κ: the domain, predicate, membership relation, constant interpretation graph and bounded-rank symbol set all have rank below κ with finite coding margins. Thus the local satisfiability hypothesis holds. This argument constructs a local model for each rank; it does not choose one for every rank simultaneously.

By rank-local compactness T has a model. Its E-reduct has the genuine Mostowski collapse onto a transitive set W by extensionality and actual well-foundedness. Transport the predicate to B⊆W and the constants to their collapse values. The naming sentences give c_a=a for every a∈V_κ, so V_κ⊆W. The elementary diagram gives the actual inclusion \((V_\kappa,\in,A)\prec(W,\in,B)\). Every predecessor of an old element is still an old element by transitivity and actual membership. The interpretation of d is an ordinal above every ξ<κ, so W is proper. This is precisely the extension property of Hayut–Karagila Proposition 3.2, and proves that κ is weakly critical.

## 5. Scope and provenance

The classical extension property is due to Keisler in the choice setting; its choiceless equivalence with weak criticality and the requisite strong inaccessibility are Hayut–Karagila's results. The rank-indexed infinitary syntax is consistent with the proposal in Duncan–Karagila–Osinski [arXiv:2612.26418v1, §6](https://arxiv.org/pdf/2612.26418v1#page=11), which permits nonwellorderable rank-bounded families; their Theorem 3.1 concerns **fully critical** rather than weakly critical cardinals, and a different unrestricted chain compactness statement. Genuine well-foundedness and recursive naming of rank-bounded sets are standard logical methods. The contribution is the specific rank-local compactness equivalence for weakly criticality, including choice-free local reflection for one set structure and the well-founded transitive collapse on the converse. No equivalence with an unrestricted notion of compactness, no tree-property equivalence, no axiom of choice, and no foundational consistency claim is inferred.

This document is a candidate paper proof, not a machine formalization or peer-reviewed theorem. Targeted public searches of the exact workshop problem, weakly critical cardinals, rank-local compactness and logic-with-well-foundedness located the cited papers and general compactness literature, not a matching answer. Direct Hexagon Math searches for “weakly critical cardinals compactness”, “CHEESE weakly critical” and “rank-local compactness” each displayed zero works. A fresh repository backlog and problem-file scan found no matching CHEESE Q1 result. Such a search is not a guarantee of priority.
