# A bounded-support obstruction to the proposed local-block construction

**Status:** partial negative result for a proposed construction, not a negative answer to Question 4.1. Paper proof; not yet formalized.

Source: A. Karagila and J. Yuan, *Critical embeddings*, arXiv:2401.02951v2, §2.3, §3.1 and §4, Question 4.1, https://arxiv.org/pdf/2401.02951v2 (July 2026 revision).

## Claim

Consider the local systems proposed in §4: at each inaccessible α in an unbounded set A below the measurable ground-model cardinal κ, add α⁺ Cohen subsets in each of countably many blocks by Add(α⁺, ω×α⁺). Permutations act within each block and include every transposition. Local filter generators fix finitely many initial blocks pointwise. Suppose the global symmetric product has the following bounded-support property:

Every hereditarily symmetric name is fixed by every automorphism supported on a single coordinate α above some bound below κ.

Then in its symmetric extension there is no elementary ultrapower embedding from a uniform ultrafilter on κ. In particular the bounded-support version of the proposed Easton product cannot supply the desired Q4.1 example.

## Proof

Write C_α for the set of Cohen subsets added in block 0 at coordinate α. The name for C_α is invariant under all local block permutations, and each individual subset is hereditarily symmetric because a local generator can fix block 0. The sequence of these sets indexed by A has an invariant name, so it belongs to the symmetric model.

We show that no choice function selecting from C_α on an unbounded subset of A exists in the symmetric model. If one did, take a hereditarily symmetric name f and a condition p forcing that its domain is unbounded in A and that it selects one member of each corresponding C_α. By the support hypothesis, choose a bound δ below κ above which every single-coordinate permutation fixes f. Strengthen p to q forcing that some ground ordinal α in A above δ belongs to the domain and that f(α) equals the Cohen subset with index ξ in block 0. Such a strengthening exists by the forcing theorem and the canonical name for C_α.

The local condition q(α) has size below α⁺. Choose a different index ζ in block 0 not mentioned by q(α). The single-coordinate automorphism π exchanging ξ and ζ fixes f and the index α. Conditions q and πq are compatible: the moved restrictions at the fresh coordinate have disjoint domains, and all other restrictions coincide. The symmetry lemma now gives incompatible forced values for f(α) under a common extension, since distinct Cohen subsets have distinct values. Contradiction.

To handle a uniform measure on κ that need not concentrate on A, put a(β)=min(A\(β+1)) for every β<κ, and consider the κ-indexed symmetric family (C_{a(β)} : β<κ). If U-choice held, there would be a U-large set B and a choice function on it. Uniformity implies B is unbounded. Its image a[B] is unbounded in A. For each α in this image choose the least β in B with a(β)=α, and use the given choice at β. This defines a choice function on an unbounded subset of A without invoking the axiom of choice, contradicting the previous paragraph.

Spector's equivalence (Theorem 2.5 of the source) now rules out an elementary ultrapower for such U. Any nonprincipal κ-complete measure on κ is uniform, so the conclusion includes the intended measures.

## Scope

The argument needs only bounded support of names, not local failure of countable choice. It does **not** rule out unbounded/full filter supports, where the chosen name could be fixed only by subgroups restricting block 0 at unboundedly many coordinates. Thus it explains why this specific support hypothesis conflicts with the ultrapower requirement and identifies what a revised construction must avoid. It does not settle Q4.1, Q4.2, or the closure condition of Q4.3.
