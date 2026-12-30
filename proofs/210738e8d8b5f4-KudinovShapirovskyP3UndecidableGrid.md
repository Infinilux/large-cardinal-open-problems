# An undecidable finitely axiomatized canonical 4-transitive subframe logic

**Status:** Complete candidate proof, checked within the project and awaiting external review. This is an extension of the [Problem 3 counterexample](KudinovShapirovskyP3SubframeNoFMP.md), not counted as a separate open problem.

**Strengthening of the negative answer to Problem 3** of Kudinov and Shapirovsky, *Two Types of Filtrations for wK4 and Its Relatives*, Studia Logica, [DOI 10.1007/s11225-025-10207-8](https://doi.org/10.1007/s11225-025-10207-8), [arXiv:2401.00457 §5](https://arxiv.org/pdf/2401.00457v4#page=20). There is a **fixed** normal unimodal logic, axiomatized over `K` by four formulas, with all these properties:

* It is canonical, and its validating frames are strongly 4-transitive and closed under induced subframes. Their class is definable by one universal first-order sentence with equality.
* Local satisfiability is co-recursively-enumerable complete; local finite satisfiability is recursively-enumerable complete. The sets of formulas having a finite model, having only infinite models, or having no model are pairwise recursively inseparable. Having a model but no finite model is co-recursively-enumerable complete.

All complexity claims concern this one logic, not the decision problem taking a frame condition as input. The construction does not address the least 4-transitive induced-subframe-hereditary logic or smaller indices.

## 1. Six closed and deletion-stable roles

Write `◇⁰φ=φ` and `Ht_j=◇^j⊤∧¬◇^{j+1}⊤`. Use the codes

```
(3,0,0), (2,1,0), (1,2,0), (2,0,1), (1,1,1), (0,2,1)
```

for roles `A,B,H₀,H₁,V₀,V₁`, respectively. For each code `c`, a directed marker consists of a spine `s₀→s₁→s₂→s₃→s₄` and, for each `i=0,1,2` with `c_i>0`, a private directed side path of length `c_i` starting at `s_i`. All edges of marker vertices are their directed marker edges. In every listed case `i+c_i<4` for each positive coordinate. Define the following closed formulas, without any role variables:

```
G_c = Ht₄ ∧ ⋀_{i:c_i>0} ◇^i(◇^{4−i}⊤ ∧ ◇ Ht_{c_i−1}),
T_c = ◇G_c.
```

A marker vertex can satisfy `Ht₄` after deletion of worlds only if it is the marker's root and retains the full spine: the spine is the only outgoing path of length four. If that root satisfies `G_c`, the guard `◇^{4−i}⊤` forces the designated depth-`i` point to be on the spine. Its spine successor has height `3−i>c_i−1`, so the indicated height successor must lie on the side path. Thus an original marker for `d` can satisfy `G_c` only if `d_i≥c_i` at each coordinate. The six codes have equal coordinate sum and are distinct, so this implies `d=c`. The complete marker satisfies its own `G_c`. The closed role formulas `A,B,H₀,H₁,V₀,V₁` are the corresponding `T_c`.

Set `D=A∨B` and define derived modalities

```
⟨H⟩φ = (A ∧ ◇(H₀ ∧ ◇(B ∧ φ))) ∨ (B ∧ ◇(H₁ ∧ ◇(A ∧ φ))),
⟨V⟩φ = (A ∧ ◇(V₀ ∧ ◇(B ∧ φ))) ∨ (B ∧ ◇(V₁ ∧ ◇(A ∧ φ))).
```

`[H]` and `[V]` are Boolean duals. Because all guards are closed, these are literally the modalities of two frame-defined binary relations, also denoted `H,V`, each with endpoints in `D` and each contained in `R²`. This is true even without any hypothesis that the six roles are pairwise disjoint on a general ambient frame.

## 2. The fixed frame class and modally finite axiomatization

The four base formulas `Σ` are the following; all abbreviations are expanded in them:

```
◇⁵p → (◇p ∨ ◇²p ∨ ◇³p ∨ ◇⁴p),
⟨H⟩p → [H]p,
⟨V⟩p → [V]p,
⟨H⟩⟨V⟩p → [V][H]p.
```

Their frame conditions, respectively, are `R⁵⊆⋃_{i=1}⁴R^i`, functionality of `H`, functionality of `V`, and the following conditional commutation: whenever there is both an `H;V` path and a `V;H` path from the same origin, their endpoints coincide. For failure of the first condition, choose `p` naming the offending endpoint. For either functional clause or the commutation clause, choose a valuation which separates the two offending endpoints. The converse directions of these exact correspondences follow directly from the diamonds and boxes. In a set where `H,V` are total functions, the last condition is their usual commutation.

For a fresh propositional variable `b`, relativize a formula by `φ↦φ^b`: commute with Boolean operations, fix propositional atoms, and replace `◇θ` by `◇(b∧θ^b)`. Let `L=K+{b→φ^b:φ∈Σ}`; this list of four modal formulas is fixed, independent of all tiling instances. Let `C` be the class of frames validating them. For every valuation, the `b`-set is an induced subframe, and for each of its points relativized truth is exactly truth under the restricted valuation; prove this by induction on formula. Conversely every induced subset can be chosen as the `b`-set, and all valuations on it extend. Therefore `C` consists exactly of those frames all of whose induced subframes validate the four base formulas. In particular `C` is induced-subframe-closed, every member is strongly 4-transitive, and the validating frames of `L` are exactly `C`. On any such frame `R*=⋃_{i=0}⁴R^i` by repeatedly shortening the first five edges of a longer path. The canonicity proof in §5 also yields `L=Log(C)`.

## 3. Grids and tori in the fixed class

Take either a grid `ℕ²` or an even-period torus `ℤ/mℤ×ℤ/nℤ` with `m,n≥2` even. At every state create one core world, giving it intended role `A` or `B` according to the parity of the coordinate sum. At every directed horizontal or vertical successor edge create a private edge world; its intended role is `H₀` or `H₁` in the horizontal case, `V₀` or `V₁` in the vertical case, selected by whether its source parity is even or odd. Put all state worlds in a single reflexive directed clique and all edge worlds in a second such clique. The only cross-arrows between cliques are the two-way incidences of each edge world with both its actual endpoints. Attach to every core world one private marker of its intended role's code. Among core worlds only the owner has an edge to this marker's root. Every core world sees all nonroot marker vertices. No marker has any edges other than its private spine and side-path edges.

In every induced subframe, core worlds remain reflexive and so cannot satisfy `Ht₄`. Nonroot marker vertices have height below four, and no marker vertex sees a marker root. By §1, points can only lose, never gain an incorrect role. In the entire coding frame, all intended roles hold. A guarded two-step `H` or `V` edge in any induced subframe therefore follows exactly the relevant successor in the original grid or torus: the intermediate role fixes the original parity of its source, ruling out mistakes from reverse incidence. Conversely every true original successor is recovered in the full coding frame. Thus on each restriction the derived relations are subrelations of the original two successor functions; their functionality holds, and paths in the two orders can only have the same common endpoint whenever both exist. This includes even period two, in which edge worlds for opposite oriented transitions are distinct and their roles select the correct orientation.

Within any restriction, a positively reachable pair of core worlds is related by at most three steps: inside a clique one step suffices, and between cliques one uses a surviving incidence and at most one within-clique step on each side. There cannot be a path from a marker to the core or to another marker. A core world reaching a marker root can use a path to its owner and that owner's arrow, taking at most four steps; a core world sees every surviving nonroot marker point directly. Paths internal to markers have length at most four. Therefore every induced subframe is strongly 4-transitive, and every such grid or torus coding frame belongs to `C`.

## 4. One reduction for finite and arbitrary satisfiability

A tiling instance is a finite set of tiles `T` and two permitted adjacency relations `E_H,E_V⊆T²`. Use fresh atoms `p_t` for tiles `t`. Let `ExactlyOne_T` assert that exactly one of these atoms holds. At a point put

```
Local_T = ⟨H⟩⊤ ∧ ⟨V⟩⊤ ∧ ExactlyOne_T
          ∧ ⋀_{t∈T} (p_t → [H] ⋁_{(t,u)∈E_H}p_u)
          ∧ ⋀_{t∈T} (p_t → [V] ⋁_{(t,u)∈E_V}p_u),
φ_T = D ∧ ⋀_{i=0}⁴ □^i(D→Local_T).
```

Empty disjunctions mean `⊥`. This is an effective translation (even polynomial in the finite adjacency tables). If `x⊨φ_T` in `C`, then all `D`-worlds in the `R*`-cone of `x` carry exactly one tile, and are closed under unique total commuting successor functions `H,V`. Pull back their labels along `(i,j)↦H^iV^j(x)`. Commutation makes the pullback a tiling of `ℕ²`. Conversely a tiling supplies the satisfying valuation at the encoded root of §3, since only state worlds satisfy `D`. Existence of a tiling of `ℕ²` is equivalent to that of `ℤ²`: a plane tiling restricts, and a quadrant tiling supplies arbitrarily large translated squares centred at zero; finitely branching compactness produces a compatible tiling of all centred squares.

If the satisfying frame is finite, those two functions act on a finite set. Each sequence of iterates of a function on that set repeats as a sequence of functions: there are `r,s≥0` and periods `m,n>0` with `H^{r+m}=H^r` and `V^{s+n}=V^s`. Therefore the tiling `(i,j)↦label(H^{r+i}V^{s+j}(x))` is periodic in `i,j` from the start, of periods `m,n`. The rectangular period block extends to a valid doubly periodic plane tiling. Conversely take a plane tiling with horizontal and vertical positive periods, double both periods to make them even, and use its torus in §3 with the pulled-back tile valuation. Thus the **same** `φ_T` has a finite model exactly for doubly periodic tilings, and any model exactly for plane tilings.

The classical sources are Robert Berger, [*The Undecidability of the Domino Problem*](https://doi.org/10.1090/MEMO/0066), Memoirs AMS 66 (1966), and Yuri Gurevich and I. O. Koryakov, [*Remarks on Berger's Paper on the Domino Problem*](https://web.eecs.umich.edu/~gurevich/Opera/16en.pdf), Siberian Math. J. 13 (1972), 319–321, Theorem 1. For the precise many-one completeness of plain and periodic tiling, see Martin Otto, [*Bisimulation-Invariant PTIME and Higher-Dimensional μ-Calculus*](https://doi.org/10.1016/S0304-3975(98)00314-4), [author's manuscript Theorem 3.5](https://www2.mathematik.tu-darmstadt.de/~otto/papers/bisimP.pdf#page=23). The ordinary tiling set is co-r.e.-complete and the doubly periodic set is r.e.-complete. Gurevich–Koryakov show pairwise recursive inseparability of periodically tileable, tileable but only aperiodically, and untileable finite tile sets. This transfers by the single translation to the corresponding three modal sets. Ordinary satisfiability is co-r.e. because unsatisfiability means derivability of the negation in the finitely axiomatized complete logic of §5; finite satisfiability is r.e. by enumerating finite labelled models and checking membership of the frame in `C` (check the base conditions on all induced subsets). This proves both completeness classifications. The intersection “satisfiable, not finitely satisfiable” is co-r.e.; its hardness follows by first taking the product of the input tile set with any fixed aperiodic tile set. The product tiles the plane iff the input tiles it, and has no periodic tiling because any periodic product would project a periodic tiling of the aperiodic factor. Apply the same translation.

## 5. Canonicity and a universal first-order definition

In any induced subframe, any specified **true** occurrence of a role admits a finite set of witness points that preserves it on further restriction. For `T_c` keep a successor satisfying `G_c` and finite paths certifying each positive length test in that `G_c` (at the root, the requisite spine-index witnesses, and the relevant side successors). Keep all their connecting paths. Each negative test of a path length then remains true at its designated vertex on deleting other points. This argument is purely semantic for the closed role formulas even on arbitrary frames: it depends only on their syntactic existential positive paths and negative path-length tests, not on any marker interpretation.

Consequently every failure of membership in `C` has a bounded-size finite witness. Some induced subframe violates one of the four base conditions, and one can keep either the length-five path with its absent shortcuts, the two distinct guarded target witnesses for a functionality failure, or the two guarded paths in opposite orders with unequal endpoints. Keep the finite role-witness sets from the preceding paragraph for all guards in the two latter cases. A constant bound on the size is uniform because the four formulas and all role codes are fixed. Thus there are only finitely many isomorphism types of forbidden induced finite graphs of that bounded size; forbidding their complete signed edge diagrams gives one universal first-order sentence with equality defining `C`. This does not assert equivalence to a universal **Horn** sentence, nor elimination of equality.

For canonicity, take the canonical frame of the finitely axiomatized `L`. Its Stone space has a compact clopen formula base, and canonical `R` is a closed relation: if `x↛y`, there is `□ψ∈x`, `¬ψ∈y`, giving a clopen nonedge rectangle. If this frame were not in `C`, the finite witness just proved provides a finite induced subframe `X` with the requisite structural failure of one of the four basic properties. Choose pairwise disjoint clopen neighborhoods `U_u` of every `u∈X`, shrinking them for each nonedge pair `(u,v)∈X²` so that there is no edge from `U_u` to `U_v`. If `u=v`, intersect both sides of the nonedge rectangle. The clopen set `W=⋃U_u` projects by `U_u↦u` homomorphically to `X` and contains `X` as an induced subset. All original positive witness paths are still present, and every forbidden path-length test at an original witness point stays true because any counterexample path would project to `X`. In the functionality and commutation failures the distinct respective endpoints and their guarded paths stay present. In the strong 4-transitivity failure the offending path remains and a short replacement path would project to a forbidden short path in `X`. Thus `W` has the same failure.

The failure on `W` now has a clopen propositional countervaluation. For functionality or commutation separate the two endpoints by a clopen set. For failure of strong 4-transitivity choose a clopen containing the path endpoint and missing all shortenings' endpoints; `⋃_{i=1}⁴ R_W^i(x)` is closed, since `W` is compact and `R_W` is closed. The set `W` and the chosen clopen valuation are each defined by a formula, because compactness makes any clopen a finite union of formula basics. Substitute these two formulas for the guard `b` and the test atom `p` in the relevant relativized axiom. Relativized semantics would falsify this instance in the canonical model, contrary to its truth lemma. This proves canonicity, and thus `L=Log(C)`.

## Prior art and scope

[He, WRS-P009423 v1, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P009423/v/1/paper.pdf#page=2) gives an earlier counterexample to the original Problem 3 at bound 11. For its scope and the improved three-step encoding, see the [comparison in the successor manuscript](KudinovShapirovskyP3ThreeStepCanonical.md#prior-art-and-scope).

Michaliszyn–Otop, [*Elementary Modal Logics over Transitive Structures* (CSL 2013), Theorems 1–2](https://doi.org/10.4230/LIPIcs.CSL.2013.563), prove the contrasting positive decidability results when a universal first-order frame sentence implies **transitivity**. The present fixed condition only implies strong 4-transitivity. Jakub Michaliszyn, [*Decidability of Elementary Modal Logics is Undecidable*](https://arxiv.org/abs/2611.11199v1), studies the uniform question of deciding decidability from a universal frame condition. In [Lemma 7](https://arxiv.org/pdf/2611.11199v1#page=10) an induced horizontal row of the infinite grid has only loops and the forward horizontal steps, so that construction has no uniform reachability bound on induced subframes. Otto's undecidability proof uses a higher-dimensional μ-calculus. No claim of the first non-FMP or undecidable subframe logic in general is made; a targeted search found no earlier exact instance of this combination.
