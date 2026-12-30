# Both global modal satisfiability metaproblems are undecidable

**Status:** complete paper proof, pending independent external review.

We answer the first question in §4 of Jakub Michaliszyn, [*Decidability of Elementary Modal Logics is Undecidable*, arXiv:2611.11199v1](https://arxiv.org/html/2611.11199v1#S4). Unlike the source's local result, a formula must hold at every world of a nonempty model. We prove the metaproblem undecidable, both on arbitrary models and on finite models, even for **equality-free universal first-order sentences over one binary relation**. The device overcoming the source's terminal-world problem is an asymmetric hub: all other worlds can see the hub, but the hub sees precisely the reflexive worlds. In particular, a terminal auxiliary world is no longer a terminal world of the expanded model, and the hub has no edge to it.

## 1. Inputs and notation

For a fixed nonempty domino system D with ℓ colors, use the source's effective universal frame sentence Φ_D. It is equivalently an equality-positive universal sentence Φ_D⁺, by the source's explicit rewrites in §3.6. A world is main if reflexive and auxiliary otherwise. The source's (1)–(4) imply that auxiliary worlds have no edges to main worlds and form disjoint directed chains of length at most ℓ edges. A complete world is a main world with an edge to the beginning of a full ℓ-edge auxiliary chain; its owned chain is unique by (5)–(6). Write Ψ_D for the source's equality-free twin-quotient version of Φ_D⁺.

We use two proved results of the source:

1. When D does not tile the plane, Lemmas 4–5 give a finite reduction of Φ_D-models. The proof selects one representative of each realized type among complete worlds and among incomplete main worlds, keeps a finite closure of selected witnesses among complete worlds and keeps their owned chains. Needed short auxiliary tails are copied as explained there.
2. When D tiles the plane, for any fresh finite system T there is a modal formula θ_T with local satisfiability over Ψ_D iff T tiles the plane, by Lemma 8 and the final argument of §3.6. Moreover in the positive direction there is such a model on the source's canonical Φ_D-frame at its reflexive B-world. Namely, θ_T is the source's hat-transform of its rooted grid formula. Its proof only transfers propositional marks onto private chain starts and does not change the frame or the chosen root. Plane and quadrant tileability agree here by compactness and translations of finite squares.

We first record a precise strengthening of input (1). For every finite collection Γ of modal formulas closed under subformulas and a Φ_D-model M, when D does not tile there is a finite Φ_D-model realizing exactly the same (loop status, Γ-type) pairs as M. In the construction of the source's Lemma 5 take every modal type among complete worlds among the initial representatives, and every modal type among incomplete main worlds among their representatives, just as that proof does. It preserves every relevant type on these worlds and on all retained or copied auxiliary tails. If there are main worlds, the source construction can be started at any such world, using as its designated formula a conjunction of the tautologies ψ ∨ ¬ψ for ψ in Γ. If there are no main worlds, start with no representatives. Add a fresh isolated copy of the generated forward tail of an auxiliary representative of each auxiliary type not yet present. The fresh tails have at most ℓ edges, have no edges to or from the previously constructed model, and have no main worlds. They create no owned chain since no main world points to them. Thus (1)–(6) remain true and no guarded complete-world clause (8)–(15) gains an instance. These tails realize exactly their original types; they cannot change any old truth value. Neither the initial construction nor the extension introduces a (loop status, Γ-type) pair not already realized. This proves the strengthening.

## 2. The equality-positive frame sentence

Write M(h,g) for the quantifier-free formula

    ¬R(h,h) ∧ R(h,g) ∧ R(g,g).

A hub is an h with some such g. Define Ξ_D as the conjunction of the following universal conditions (all displayed free frame variables are universally quantified):

- If M(h,g) and M(h',g'), then h=h'.
- If M(h,g), then x=h or R(x,h) for every x, and R(h,x) iff R(x,x) for every x.
- If M(h,g), then every clause of Φ_D⁺ holds when all its bound variables range over worlds different from h. More explicitly, for each universal clause with quantifier-free matrix θ(x₁,…,xₖ), add the universal closure of
  ¬M(h,g) ∨ (x₁=h) ∨ … ∨ (xₖ=h) ∨ θ(x₁,…,xₖ).
- No walk of ℓ+2 edges consists entirely of loopless worlds (vertices of a walk may repeat). Write the negation of the conjunction of its ℓ+3 looplessness tests and its ℓ+2 edge atoms.

This is an effective equality-positive universal sentence. If there is no hub, the frame has no edge from a loopless to a reflexive world, by the definition of M. Its only imposed extra condition is the loopless path bound. If there is a hub, removing it gives a Φ_D-frame. Every old world sees the hub, and the hub sees precisely the old reflexive worlds. Conversely, start with any Φ_D-frame with at least one main world and adjoin a new loopless point with exactly these connections. The new point is the only hub: every old auxiliary world has edges only to other auxiliary worlds and to the loopless new point, and every old main world is reflexive. Its outgoing edges go to main worlds, so any all-loopless walk stops if it reaches the hub. The old all-loopless walks have length at most ℓ, and one extra edge to the hub is allowed. The resulting frame satisfies Ξ_D.

## 3. The non-tiling case: global finite model property

Fix any input modal sentence φ and any Ξ_D-model satisfying it globally.

**No hub.** Filtrate through the truth values of the subformulas of φ, together with the loop status and, on loopless worlds, the maximum length of a path starting there. In this case paths starting at loopless worlds remain loopless, and that length is at most ℓ+1. For each realized augmented type choose a representative and connect its class to every class containing an original successor of its representative. This finite representative filtration preserves the subformula types by induction: truth of a diamond is exactly existence of an original successor of the appropriate type, and all members of the target class agree on the inner subformula. A reflexive representative gives a loop on its class. A loopless representative can only point to a loopless class of strictly smaller length, so stays loopless. Thus no hub appears, and the limiting path bound persists. Every class still satisfies φ.

**With a hub.** Write h for the hub. For each subformula ψ let ε_ψ be its truth value at h in the original model. Translate ψ recursively for evaluation on the old frame: the translation fixes atoms and commutes with Boolean connectives; it sends ◇ψ to the disjunction of the constant ε_ψ and the diamond of the translation of ψ. At an old world this translation computes exactly the original full-model truth values, by induction and the fact that the one deleted successor h was visible from every old world.

Apply the strengthening from §1 to the old Φ_D-model and to all translations and their subformulas. The finite old model thus obtained has exactly the same realized translated types with the same loop statuses. In particular there is still a reflexive old world since h was a hub. Adjoin the hub by the construction in §2 and keep its original valuations. Simultaneous induction on subformulas verifies that the hub has exactly the original truth values ε_ψ and that old worlds realize the original full-model types. At old worlds the diamond step uses its translated old successors and the unchanged inner truth value at h; at h it uses precisely the existence of an old reflexive world of the relevant translated type, which the finite reduction preserves in both directions. Atomic and Boolean cases are immediate. Thus φ still holds everywhere. This completes the global finite model property for Ξ_D in the non-tiling case. Interleaving finite-model search and first-order refutation of Ξ_D ∧ ∀x ST_x(φ) decides global satisfiability in this case.

## 4. Removing equality, including the global decision procedure

Let Ω_D be the equality-free universal sentence obtained from Ξ_D by replacing positive equality with the source's twin predicate. By Lemma 9(1), Ω_D holds precisely when the twin quotient satisfies Ξ_D. Twins have identical incoming and outgoing neighborhoods and the quotient map reflects the binary edge relation as well as preserving it. Consequently a twin class over a looped point has all internal edges, and a twin class over a loopless point has none. A frame whose edge relation is the full pullback along a surjection to a Ξ_D-frame satisfies Ω_D (source Lemma 9(2)).

For clarity, the source's local valuation translation gives the following global version. Let A_s be a fresh marker for each truth assignment s to the atoms of the input φ. Interpret it on quotient worlds as the availability of a twin with assignment s. Use the source translation of subformulas, i.e. evaluate an original atom according to s and translate a diamond using a disjunction over all available assignments at its target. Write φ^s for the result with initial assignment s. Then φ is globally satisfiable on Ω_D iff the formula

    (∨_s A_s) ∧ ∧_s (A_s → φ^s)

is globally satisfiable on Ξ_D. Forward, label the quotient by all actually realized assignments in each fiber. Backward, use one copy of each world for each of its available assignments and take the full edge pullback. The first clause ensures every fiber is nonempty. The usual induction, with the diamond choosing a successor fiber and an assignment available there, gives the equivalence for every copy, proving the global equivalence. In particular the non-tiling side of our reduction gives decidable global satisfiability for Ω_D itself.

## 5. The tiling case for the equality-free sentence

Fix D that tiles the plane, and use the input θ_T supplied in §1. Pick a fresh letter t. Define Rel_t recursively by guarding each diamond's successor with ¬t (and commuting with Boolean connectives). At a world with ¬t this is evaluation in the submodel induced by all ¬t worlds. Put V₀=⊤ and V_(i+1)=◇(¬t ∧ V_i). The reduction maps T to the formula

    [¬t → ◇t] ∧ [t → (□¬t ∧ V_(ℓ+2) ∧ ◇(¬t ∧ Rel_t(θ_T)))].

We show that global models on Ω_D of this formula are exactly possible when T tiles the plane.

In any such model some t-world exists by nonemptiness and the first conjunct. Every t-world is loopless by □¬t. Take the twin quotient; it satisfies Ξ_D. If there is no hub, every path starting at a loopless world remains loopless and has length at most ℓ+1, even after pulling back edges to the original frame. This contradicts the requirement V_(ℓ+2). Thus a hub class exists in the quotient, and every one of its copies is marked t: any unmarked copy would have to see a t-world, but its successors are all reflexive and thus not marked. Conversely a t-world outside the hub class is loopless, all of its successors outside that class remain loopless, and the same holds for every loopless world outside that class. A path witnessing V_(ℓ+2) cannot enter the t-marked hub class. It would therefore be an all-loopless path of forbidden length. Hence t marks exactly the hub class.

Delete the hub class. The remaining nonempty frame is the full edge pullback of the core Ξ_D-quotient frame without its hub. That core satisfies Φ_D. Applying the source's Lemma 9(2) to Φ_D⁺ shows that the remaining original frame satisfies Ψ_D; it is not necessary to assume that twin equivalence is unchanged by deleting the hub. The final diamond at any t-world now gives local satisfiability of θ_T on Ψ_D by relativization. Therefore T tiles the plane.

Conversely, if T tiles, take the source's canonical Φ_D-model realizing θ_T at a reflexive world, and adjoin the hub h as in §2. Mark just h with t. The new frame satisfies Ξ_D and therefore Ω_D by the identity pullback of the equality-positive sentence. All old worlds see h and h has no t-successor. The reflexive selected world realizes Rel_t(θ_T) and its self-loop supplies the arbitrarily long path avoiding t. All conjuncts thus hold globally.

The assignment T↦the displayed modal formula is computable and D is fixed. Hence the tiling problem reduces to global satisfiability on Ω_D whenever D tiles. For variable D the assignment D↦Ω_D is effective, and its global satisfiability problem is decidable exactly when D does not tile. An algorithm deciding the metaproblem would decide plane tiling, which is impossible. ∎

## 6. Finite global satisfiability

Every forward and backward step of §5 preserves finiteness as a restriction, quotient, full inverse image by a finite-fiber valuation simulation, or addition of one hub. In particular the following independently sufficient periodic argument applies. If D has a doubly periodic tiling, use θ_T from the same source local formula with the hat-transform. For finite Ψ_D-models its local satisfiability is equivalent to doubly periodic T-tileability: the finite region carries commuting horizontal and vertical successor maps, and eventual periodicity of each map supplies periods; conversely the common-period torus supplies a finite canonical frame with a reflexive witnessing root. These exact two directions, including the modal substitution on that root, are recorded in §§2–4 of the [finite-local proof](./MichaliszynFiniteLocalSatisfiabilityMetaproblem.md). The §5 equivalence therefore reduces periodic tileability to finite global satisfiability on Ω_D. If D has no tiling, §3 and the finite-fiber construction of §4 give the global finite model property, so finite global satisfiability is decidable. By [Gurevich–Koryakov, *Remarks on Berger's Paper on the Domino Problem*, Theorem 1](https://web.eecs.umich.edu/~gurevich/Opera/16en.pdf#page=1), the periodic-tileable and non-tileable finite Wang systems are recursively inseparable. Therefore finite global decidability is also an undecidable metaproblem (even without deciding the intermediate behavior).

The argument retains the source's pair-color encoding and local hardness reduction; the new mechanism is the asymmetric hub, the global finite-model argument preserving all realized types, and the hub-class argument after twin elimination.
