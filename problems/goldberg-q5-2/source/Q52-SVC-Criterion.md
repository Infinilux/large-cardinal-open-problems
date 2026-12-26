# Q5.2: the local ordinal-product criterion and why global SVC is not a case

**Status:** This is a checked conditional route, not an answer to Q5.2 from bare rank Berkeley. In particular, global SVC is **not** a compatible extra hypothesis here.

## Checked local construction

In `Goldberg/Q52SVC.lean` (commit [441c967](https://github.com/Infinilux/goldberg-q5-1/commit/441c9670e777a42b8885a05783a55d190de533f1)), work in the original internal ZF model. Let U be a normal uniform ultrafilter on regular δ. On a U-large set S, let every a ∈ S have actual cofinality γ < a. Let Fₐ be the set of strictly increasing γ-cofinal sequences in a.

It suffices to find **some** collecting set W with W ∩ Fₐ ≠ ∅ for each a ∈ S, and one actual surjection p : X × η ↠ W, where η is an ordinal and Hartogs(P(X)) < δ.

For each a, let iₐ be the least ordinal index i < η such that the i-th product row meets Fₐ. Replacement produces the actual graph of a ↦ iₐ; it does not choose any particular cofinal sequence. Separate the pool consisting of all witnesses from the selected row of each target. A cofinal sequence has only one target (its supremum), so the resulting local fiber is the image of a subset of X, not a union of rows coming from other targets. Its partial surjection extends to a total one for that fiber, using one default witness whose existence was established **at that point**. Thus X ↠ Pₐ internally.

The earlier checked `pool_local_onto` proves that every internal collecting pool has Pₐ ↠ a on a U-large subset. Choose such an a above Hartogs(P(X)) using uniformity. Composition gives X ↠ a, contradicting the Hartogs bound (the fibers of a surjection to an ordinal inject that ordinal into P(X)).

The exact checked target is `regulars_large_of_local_product_cover`: if such a product presentation is available for the homogeneous singular family on the **same** measured ordinal, its measure must concentrate on regular cardinals. `weaklyMahlo_of_local_product_cover` reaches Mahloness; `question52_of_rankBerkeley_local_product` invokes the now-checked arbitrarily high normal measure theorem.

The remaining step is to derive this **local** product presentation (or a weaker local thinness bound) for a suitable high normal measure from rank Berkeley alone. Goldberg 2.24 provides a collecting set whose Scott cardinal bound depends on the length of the indexed family. It does not supply a single small X and an ordinal of arbitrary size with the stated product presentation.

## Why a global SVC assumption would be inconsistent with rank Berkeley

This section is a **paper-level argument**, not a formal Lean theorem. See Duncan–Goldberg–Karagila, [*Large cardinals, small violations of choice* (2026), Fact 2.2 and Theorem 3.5](https://arxiv.org/pdf/2611.05140#page=6), and Goldberg, [*Measurable cardinals and choiceless axioms*, Theorem 4.11](https://arxiv.org/pdf/2106.05916#page=21). The small-forcing argument in the former applies equally to the universe if the universe itself satisfies SVC.

Assume global SVC. By the equivalence with small forcing restoring Choice, there is a set forcing P such that in a generic extension V[G], Choice holds. In that extension choose a regular uncountable cardinal δ above both the size of P and the ground-model ordinal beyond which Goldberg 4.11 applies. Then δ is already regular in V: a ground-model short cofinal sequence or collapse would persist in the extension.

1. Small forcing cannot destroy ground-model stationarity at this δ. For a name of a club below δ, choose a condition in G forcing that it is a club. For each α < δ, the possible decided values of the least subsequent point of that club are indexed by conditions in P below the chosen condition (each deciding condition gives at most one value). This set of possible ordinal values is an actual ground-model set, by the forcing relation. Its supremum is bounded below δ, since this is true in V[G], where |P| < δ. The function of these bounds belongs to V. Its limit closure points above a fixed initial bound form a ground-model club contained in the named extension club. In particular S = Eᵟω, the countable-cofinality stratum as computed in V, remains stationary.
2. In the choice extension split this same S into δ many pairwise disjoint stationary subsets, and fix a name for the sequence of pieces. Work below a condition forcing this partition. For each index i < δ, its actual piece in the extension is the union, over conditions in G below that condition, of the ground-model sets of points whose membership in piece i is forced by the respective condition. At least one of these ground-model sets is stationary in the extension, since |P| < δ. It is then stationary in the ground model.
3. By regularity of δ and Choice in the extension, one fixed condition q ∈ G works for δ-many indices. In V, form Tᵢ = {α < δ : q forces α to belong to the i-th piece} and the set of indices i for which Tᵢ is ground-model stationary. The latter index set is in V by Separation and is unbounded (indeed has size δ in the extension). It therefore has order type δ in V. All the corresponding Tᵢ are disjoint stationary subsets of the ground S.
4. But Eᵟω is thin: when α has cofinality ω, an increasing cofinal ω-sequence of successors in α has closed unbounded range avoiding Eᵟω. Goldberg 4.11 says that for sufficiently high regular δ, a thin stationary set is a disjoint union of at most λ ordinary-club atoms, modulo nonstationarity, where λ is rank Berkeley. For such high δ, the completeness used in the proof of 4.11 ensures that each stationary subset of S meets one of these atoms stationarily. Two disjoint stationary subsets cannot meet the same atom stationarily. Assigning to each piece the least suitable atom index produces an injection δ → λ, contradiction.

Thus the formal specialization `question52_of_rankBerkeley_and_svc` cannot be treated as a positive consistent-extra-hypothesis branch. Only the local criterion is relevant for the unrestricted problem.

### Relation to the 2026 dichotomy

Theorem 3.5 of Duncan–Goldberg–Karagila is already enough to exclude SVC in L(P(Ord)) in this setting: the proof obtains high regular cardinals with a maximal stationary partition of the countable-cofinality stratum, and the inner model and universe have the same sets of ordinals (and hence those stationarity computations). Their Theorem 3.3 uses an actual supercompact cardinal, rather than just Goldberg's almost-supercompact rank-reflection witnesses. Neither that dichotomy nor global SVC is a valid derivation of the specific local product presentation.
