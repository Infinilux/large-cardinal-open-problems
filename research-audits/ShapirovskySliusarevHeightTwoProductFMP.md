# Product finite-model property already fails at height two

**Status:** complete paper proof, pending independent review.

**Source.** Ilya Shapirovsky and Vladislav Sliusarev, *Locally tabular products of modal logics*, J. Symbolic Logic (2026), [DOI 10.1017/jsl.2026.10203](https://doi.org/10.1017/jsl.2026.10203), §6.2 “Product fmp and products of small height”; [arXiv:2404.01670, §5.2, p. 14](https://arxiv.org/pdf/2404.01670#page=14). The authors ask about the product finite-model property when the bounded-cluster factor has height two. Here it fails with **both** factors of height two, one a unimodal reflexive/transitive logic with singleton clusters, and the other a trimodal logic. This is the least possible height for the bounded-cluster factor: their Corollary 6.7 (arXiv 5.7) gives the positive result at height one. The proof adapts their saw formula and strict-column-inclusion argument from Propositions 6.3–6.4 (arXiv 5.3–5.4). The new point is that a height-two reflexive star suffices for the vertical quantifiers, and the horizontal root and row level can be replaced by one infinite row cluster.

The **product** finite-model property means characterization by a class of finite direct-product frames. It is stronger than the ordinary finite-model property, which does hold for our product logic by local tabularity. We do not require both factors to have bounded clusters or both to be unimodal.

## 1. The factors and their heights

On the horizontal side, let X have disjoint row points v_i and terminal points w_i, both indexed by i∈ℤ. For its three modal relations put

- S = {v_i:i∈ℤ} × {v_i:i∈ℤ};
- L = {(v_i,w_i):i∈ℤ};
- R = {(v_i,w_{i+1}):i∈ℤ}.

There are no other edges. Let H=Log(X). The reachability preorder has one infinite row cluster below all the singleton terminal clusters, and no strict comparabilities among terminals. Reachability is the reflexive closure of the union of the three relations and its square. Thus H has pretransitivity index at most two and has height exactly two: the usual compound height-two axiom is valid in X and the height-one axiom is not. For any m fixed propositional variables there are at most 2^m atomic vectors. Given a valuation, a terminal is classified by its atomic vector. A row is classified by its triple of atomic vectors at (v_i,w_i,w_{i+1}) together with the set of all row triples realized in X. This finite profile determines every formula in those m variables, by induction: the L and R modalities read the second and third vector, respectively, and the S modality runs over precisely the globally realized row triples, with the same global set in every row profile. At a terminal all diamonds are false. The pool of profiles across all valuations is finite, so H is locally tabular.

On the vertical side, let U be the reflexive star with root z and leaves y_j indexed by j∈ℤ; its transitive reflexive relation T consists of all loops and the edges zTy_j. Let K=Log(U). There are exactly two levels in reachability, and each reachability cluster is a singleton. The height and the bounded-cluster property of K follow from the corresponding modal axioms valid in U, with the height-one axiom falsified in U. This logic too is locally tabular: a leaf is classified by its atomic vector, and a root by its vector and the set of vectors realized at leaves. Or use the finite-height criterion for transitive unimodal logics. By the locally tabular product criterion in Shapirovsky–Sliusarev Theorem 4.21 / Corollary 4.22 (arXiv Theorem 3.23 / Corollary 3.24), K×H is locally tabular since both factors are Kripke complete and locally tabular and K has bounded clusters. The usual coordinate permutation identifies K×H with H×K after renaming its modalities; we work with horizontal coordinate first below.

## 2. A consistent formula with no finite product witness

Write diamonds with their relation names as subscripts, and let

> Φ = ◇_S⊤ ∧ □_S◇_T(◇_L¬p ∧ ◇_R p) ∧ □_S□_T(◇_L p → ◇_R p).

This is Shapirovsky–Sliusarev’s saw formula, with the vertical modality referring to the star. On X×U make p true exactly at the points (w_i,y_j) with j<i, and false everywhere else. At (v_0,z), the first conjunct holds by the row cluster; for the second conjunct, every row v_i has the witness y_i, since p fails at (w_i,y_i) and holds at (w_{i+1},y_i); for the third conjunct, all compared columns are in T(z) and the truth set of p at w_i is contained in that at w_{i+1}. In particular Φ is consistent with H×K, since X×U is in its defining class of products.

Now suppose Φ holds at a point (a,b) in any direct-product frame A×B validating H×K under all valuations. Each modal formula in H is valid in A: its horizontal rendering belongs to H×K, and any A-valuation can be pulled back coordinatewise to A×B (both factors are nonempty). In particular, the two horizontal modalities L and R on A are partial functions, by the global validity of ◇_L q→□_L q and ◇_R q→□_R q in X. Also the formula

> ◇_S◇_R q → ◇_S◇_L q

belongs to H. Indeed at each row of X the sets reached by S then R and by S then L are both the entire set of terminals (ℤ indexing makes the two ranges identical), and at each terminal both are empty. Taking singleton valuations for q in A shows that, whenever aS u and uR e, there exists u′ with aS u′ and u′L e. This is the direction actually used below.

Fix Y=T_B(b), and for c∈A put P(c)={y∈Y : (c,y) satisfies p under the valuation witnessing Φ}. From the first conjunct take u₀ with aS u₀. For any u with aS u, the second conjunct produces some y∈Y and unique L- and R-successors c,d in A of u, with y∈P(d)∖P(c). These successors do not depend on the column, since the product keeps the B-coordinate in both horizontal moves and the two horizontal relations are partial functions. The third conjunct, evaluated at all y∈Y for this same u, gives P(c)⊆P(d). Thus P(c)⊊P(d). By the horizontal composition axiom there is a new row u′ with aS u′ and u′L d, so its unique L-successor is precisely d. Starting with u₀, iterate to get c₀,c₁,… with P(c₀)⊊P(c₁)⊊⋯. In particular both A and Y are infinite. This derivation needs no condition on the vertical T relation in the arbitrary product beyond having the same successor set Y independent of the horizontal coordinate; the second conjunct ensures Y is nonempty.

The invalid formula ¬Φ of H×K is therefore valid on every finite product frame that validates H×K. Any class of finite product frames characterizing H×K would consist of such frames and would validate ¬Φ, a contradiction. This proves failure of the product finite-model property in the specified exact height-two regime.
