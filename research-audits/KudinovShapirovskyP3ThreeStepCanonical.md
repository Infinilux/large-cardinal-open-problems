# An undecidable finitely axiomatized canonical 3-transitive subframe logic

**Status:** Complete candidate proof, checked within the project and awaiting external review. This lowers the reachability bound of the [four-step proof](KudinovShapirovskyP3UndecidableGrid.md), not counted as a separate open problem.

**Strengthening of the negative answer to Problem 3** of Kudinov and Shapirovsky, *Two Types of Filtrations for wK4 and Its Relatives*, Studia Logica, [DOI 10.1007/s11225-025-10207-8](https://doi.org/10.1007/s11225-025-10207-8), [arXiv:2401.00457 §5](https://arxiv.org/pdf/2401.00457#page=20). There is a **fixed** normal unimodal logic, axiomatized over `K` by four formulas, with all these properties:

* It is canonical, and its validating frames are strongly 3-transitive and closed under induced subframes. Their class is definable by one universal first-order sentence with equality.
* Local satisfiability is co-recursively-enumerable complete; local finite satisfiability is recursively-enumerable complete. The sets of formulas having a finite model, having only infinite models, or having no model are pairwise recursively inseparable. Having a model but no finite model is co-recursively-enumerable complete.

All complexity claims concern this one logic, not the decision problem taking a frame condition as input. The construction does not address the least 3-transitive induced-subframe-hereditary logic; the minimum over our effective class is either 2 or 3.

The notation ⟨H⟩, ⟨V⟩ below means the following guarded programs using the six closed roles of §1:

```
⟨H⟩φ = (A ∧ ◇(H₀ ∧ ◇(B ∧ φ))) ∨ (B ∧ ◇(H₁ ∧ ◇(A ∧ φ))).
⟨V⟩φ = (A ∧ ◇(V₀ ∧ ◇(B ∧ φ))) ∨ (B ∧ ◇(V₁ ∧ ◇(A ∧ φ))).
```

Their duals are [H], [V], and D means A∨B.

## 1. Eight closed marker tests

A distinct integer i=0,...,7 is assigned to each of the six individual roles A,B,H₀,H₁,V₀,V₁ and to the two group tags State and Edge. Set d=9. Construct marker i from a directed spine s₀→s₁→...→s_d with one additional private side path of length d−i−1 starting at s_i. Call these the original arrows. In addition, put an arrow from x to y whenever there is an original directed path from x to y of length at least three. No marker has edges outside itself.

Every induced restriction of a marker has strong 2-transitivity: three composable arrows expand to an original path of length at least three, so the direct arrow between the original endpoints is retained. Write Ht_j=◇^j⊤∧¬◇^{j+1}⊤, allowing ◇⁰ψ=ψ, and define

    γ_i = Ht_d ∧ ◇^i(◇^{d−i}⊤ ∧ ◇Ht_{d−i−2}).

Only the root of original marker i can satisfy γ_i after deletion of vertices, and it satisfies it in the full marker. Indeed expand each edge, including each shortcut, to the nonempty original path which generated it. An actual path of d edges can only be the original full spine from s₀: original paths have length at most d, the only original path of length d is the spine, and every shortcut expands to at least three edges. Hence Ht_d requires all spine vertices and no nonroot satisfies it. In the positive guarded test, concatenating the i-edge witness with the d−i-edge continuation again forces the full spine, so the guarded world is exactly s_i. Its original spine successor still has height d−i−1. A shortcut successor has original and current height at most d−i−3: the prefix of length ≥3 followed by any original path from its endpoint cannot exceed the original maximum d−i from s_i. The only possible successor of height d−i−2 is therefore the original side successor at index i, which exists only for code i and has exactly that height when the marker is intact.

Use γ_State, γ_Edge and γ_t for the γ_i assigned to those tags. For each role t, let g(t) be its group: State for A,B and Edge for H₀,H₁,V₀,V₁. The closed role formula is

    T_t = ◇γ_{g(t)} ∧ ◇γ_t .

As before A,B,H₀,H₁,V₀,V₁ in the two derived modalities stand for these formulas. Those modalities continue to define the same guarded length-two relations on arbitrary frames, regardless of any overlap of role formulas outside the coding stock.

## 2. The fixed frame class and modally finite axiomatization

The four base formulas `Σ` are the following; all abbreviations are expanded in them:

```
◇⁴p → (◇p ∨ ◇²p ∨ ◇³p),
⟨H⟩p → [H]p,
⟨V⟩p → [V]p,
⟨H⟩⟨V⟩p → [V][H]p.
```

Their frame conditions, respectively, are `R⁴⊆⋃_{i=1}³R^i`, functionality of `H`, functionality of `V`, and the following conditional commutation: whenever there is both an `H;V` path and a `V;H` path from the same origin, their endpoints coincide. For failure of the first condition, choose `p` naming the offending endpoint. For either functional clause or the commutation clause, choose a valuation which separates the two offending endpoints. The converse directions of these exact correspondences follow directly from the diamonds and boxes. In a set where `H,V` are total functions, the last condition is their usual commutation.

For a fresh propositional variable `b`, relativize a formula by `φ↦φ^b`: commute with Boolean operations, fix propositional atoms, and replace `◇θ` by `◇(b∧θ^b)`. Let `L=K+{b→φ^b:φ∈Σ}`; this list of four modal formulas is fixed, independent of all tiling instances. Let `C` be the class of frames validating them. For every valuation, the `b`-set is an induced subframe, and for each of its points relativized truth is exactly truth under the restricted valuation; prove this by induction on formula. Conversely every induced subset can be chosen as the `b`-set, and all valuations on it extend. Therefore `C` consists exactly of those frames all of whose induced subframes validate the four base formulas. In particular `C` is induced-subframe-closed, every member is strongly 3-transitive, and the validating frames of `L` are exactly `C`. On any such frame `R*=⋃_{i=0}³R^i` by repeatedly shortening the first four edges of a longer path. The canonicity proof in §5 also yields `L=Log(C)`.

## 3. Grids and tori with three-step reachability

For a quadrant grid ℕ² or a torus ℤ/mℤ × ℤ/nℤ with both periods even and at least 2, introduce one state world per point and one edge world per directed horizontal or vertical successor edge. Each family forms its own complete directed clique with loops. The only cross-clique arrows are the symmetric incidence arrows between an edge world and its two endpoints. State roles A and B distinguish even and odd coordinate sum. Horizontal edge roles H₀ and H₁ distinguish the parity of the source of the edge, and V₀ and V₁ do likewise for vertical edges. Include one disjoint copy of each of the eight markers. Every core world points to every nonroot marker vertex. A group marker's root is seen from exactly all core worlds of that group. An individual marker t's root is seen from all worlds of that exact role and from all core worlds of the opposite group, but from no other worlds. These are the only arrows to marker roots, and there are no arrows from any marker to the core.

In every induced restriction, each core world still has its loop, so cannot satisfy any γ_i. Neither a nonroot marker nor a root of a different code can satisfy γ_i by the marker argument, and no marker points to any marker root. A surviving role T_t thus implies the intended group and intended individual role: the former eliminates the leakage of the individual marker to the opposite group. Full grid and torus frames realize every intended role. It follows exactly as in the four-step construction that the guarded H,V relations on every restriction are subrelations of the original successors, with equality on full coding frames. In particular, functionality and conditional commutation hold on every restriction, including period two.

To check all positive distances in any induced restriction, two retained core worlds in the same clique have a direct arrow; a positively reachable pair in different cliques has distance at most three by using one surviving cross-incidence and at most one move on each side. Every retained nonroot marker world is directly seen from each retained core world. The group-tag root of the origin's group is directly seen; if the other group's root is reachable, there is a surviving cross-incidence and the origin can reach a world of that other group in at most two moves, hence the root in at most three. An individual root t is directly seen from the group opposite g(t). An origin in g(t) can reach that root in two moves if a t-world survives, using its own clique. If no t-world survives yet that root is reachable, a path to it must visit the opposite group, which can be reached in at most two moves via a surviving cross-incidence. Its root then takes at most three moves. Internal marker distances are at most two by shortcutting, and no other reachable pairs occur. Thus every restriction satisfies R⁴⊆R∪R²∪R³. The constructed logic itself has index exactly three: in the quadrant encoding, choose edge worlds e and f whose endpoint sets are disjoint, a state y incident to e, and a state x incident to neither. The induced restriction to {x,y,e,f} has x→y→e→f, but no path of length at most two from x to f. This restriction is in C and disproves 2-transitivity.

## 4. One reduction for finite and arbitrary satisfiability

A tiling instance is a finite set of tiles `T` and two permitted adjacency relations `E_H,E_V⊆T²`. Use fresh atoms `p_t` for tiles `t`. Let `ExactlyOne_T` assert that exactly one of these atoms holds. At a point put

```
Local_T = ⟨H⟩⊤ ∧ ⟨V⟩⊤ ∧ ExactlyOne_T
          ∧ ⋀_{t∈T} (p_t → [H] ⋁_{(t,u)∈E_H}p_u)
          ∧ ⋀_{t∈T} (p_t → [V] ⋁_{(t,u)∈E_V}p_u),
φ_T = D ∧ ⋀_{i=0}³ □^i(D→Local_T).
```

Empty disjunctions mean `⊥`. This is an effective translation (even polynomial in the finite adjacency tables). If `x⊨φ_T` in `C`, then all `D`-worlds in the `R*`-cone of `x` carry exactly one tile, and are closed under unique total commuting successor functions `H,V`. Pull back their labels along `(i,j)↦H^iV^j(x)`. Commutation makes the pullback a tiling of `ℕ²`. Conversely a tiling supplies the satisfying valuation at the encoded root of §3, since only state worlds satisfy `D`. Existence of a tiling of `ℕ²` is equivalent to that of `ℤ²`: a plane tiling restricts, and a quadrant tiling supplies arbitrarily large translated squares centred at zero; finitely branching compactness produces a compatible tiling of all centred squares.

If the satisfying frame is finite, those two functions act on a finite set. Each sequence of iterates of a function on that set repeats as a sequence of functions: there are `r,s≥0` and periods `m,n>0` with `H^{r+m}=H^r` and `V^{s+n}=V^s`. Therefore the tiling `(i,j)↦label(H^{r+i}V^{s+j}(x))` is periodic in `i,j` from the start, of periods `m,n`. The rectangular period block extends to a valid doubly periodic plane tiling. Conversely take a plane tiling with horizontal and vertical positive periods, double both periods to make them even, and use its torus in §3 with the pulled-back tile valuation. Thus the **same** `φ_T` has a finite model exactly for doubly periodic tilings, and any model exactly for plane tilings.

The classical sources are Robert Berger, [*The Undecidability of the Domino Problem*](https://doi.org/10.1090/MEMO/0066), Memoirs AMS 66 (1966), and Yuri Gurevich and I. O. Koryakov, [*Remarks on Berger's Paper on the Domino Problem*](https://web.eecs.umich.edu/~gurevich/Opera/16en.pdf), Siberian Math. J. 13 (1972), 319–321, Theorem 1. For the precise many-one completeness of plain and periodic tiling, see Martin Otto, [*Bisimulation-Invariant PTIME and Higher-Dimensional μ-Calculus*](https://doi.org/10.1016/S0304-3975(98)00314-4), [author's manuscript Theorem 3.5](https://www2.mathematik.tu-darmstadt.de/~otto/papers/bisimP.pdf#page=23). The ordinary tiling set is co-r.e.-complete and the doubly periodic set is r.e.-complete. Gurevich–Koryakov show pairwise recursive inseparability of periodically tileable, tileable but only aperiodically, and untileable finite tile sets. This transfers by the single translation to the corresponding three modal sets. Ordinary satisfiability is co-r.e. because unsatisfiability means derivability of the negation in the finitely axiomatized complete logic of §5; finite satisfiability is r.e. by enumerating finite labelled models and checking membership of the frame in `C` (check the base conditions on all induced subsets). This proves both completeness classifications. The intersection “satisfiable, not finitely satisfiable” is co-r.e.; its hardness follows by first taking the product of the input tile set with any fixed aperiodic tile set. The product tiles the plane iff the input tiles it, and has no periodic tiling because any periodic product would project a periodic tiling of the aperiodic factor. Apply the same translation.

## 5. Canonicity and a universal first-order definition

In any induced subframe, any specified **true** occurrence of a role admits a finite set of witness points that preserves it on further restriction. Keep both chosen successors for the group and the individual role, and paths certifying every positive test in their γ formulas; this includes the positive part of each exact-height test. The negative tests are all prohibitions on paths of fixed length at these same points. They stay true on restriction. This argument is syntactic and works for the closed role formulas on arbitrary frames; it does not require the marker construction.

Consequently every failure of membership in `C` has a bounded-size finite witness. Some induced subframe violates one of the four base conditions, and one can keep either the length-four path with its absent shortcuts, the two distinct guarded target witnesses for a functionality failure, or the two guarded paths in opposite orders with unequal endpoints. Keep the finite role-witness sets from the preceding paragraph for all guards in the two latter cases. A constant bound on the size is uniform because the four formulas and all role codes are fixed. Thus there are only finitely many isomorphism types of forbidden induced finite graphs of that bounded size; forbidding their complete signed edge diagrams gives one universal first-order sentence with equality defining `C`. This does not assert equivalence to a universal **Horn** sentence, nor elimination of equality.

For canonicity, take the canonical frame of the finitely axiomatized `L`. Its Stone space has a compact clopen formula base, and canonical `R` is a closed relation: if `x↛y`, there is `□ψ∈x`, `¬ψ∈y`, giving a clopen nonedge rectangle. If this frame were not in `C`, the finite witness just proved provides a finite induced subframe `X` with the requisite structural failure of one of the four basic properties. Choose pairwise disjoint clopen neighborhoods `U_u` of every `u∈X`, shrinking them for each nonedge pair `(u,v)∈X²` so that there is no edge from `U_u` to `U_v`. If `u=v`, intersect both sides of the nonedge rectangle. The clopen set `W=⋃U_u` projects by `U_u↦u` homomorphically to `X` and contains `X` as an induced subset. All original positive witness paths are still present, and every forbidden path-length test at an original witness point stays true because any counterexample path would project to `X`. In the functionality and commutation failures the distinct respective endpoints and their guarded paths stay present. In the strong 3-transitivity failure the offending path remains and a short replacement path would project to a forbidden short path in `X`. Thus `W` has the same failure.

The failure on `W` now has a clopen propositional countervaluation. For functionality or commutation separate the two endpoints by a clopen set. For failure of strong 3-transitivity choose a clopen containing the path endpoint and missing all shortenings' endpoints; `⋃_{i=1}³ R_W^i(x)` is closed, since `W` is compact and `R_W` is closed. The set `W` and the chosen clopen valuation are each defined by a formula, because compactness makes any clopen a finite union of formula basics. Substitute these two formulas for the guard `b` and the test atom `p` in the relevant relativized axiom. Relativized semantics would falsify this instance in the canonical model, contrary to its truth lemma. This proves canonicity, and thus `L=Log(C)`.

## Prior art and scope

Michaliszyn–Otop, [*Elementary Modal Logics over Transitive Structures* (CSL 2013), Theorems 1–2](https://doi.org/10.4230/LIPIcs.CSL.2013.563), prove the contrasting positive decidability results when a universal first-order frame sentence implies **transitivity**. The present condition implies strong 3-transitivity but not transitivity. Michaliszyn–Otop [arXiv:2611.11199](https://arxiv.org/abs/2611.11199) solve the different uniform meta-decision problem for arbitrary universal frame conditions. Their construction uses grid coding for undecidable local satisfiability but does not give the combination of bounded reachability, hereditary modally defined fixed conditions, canonicity, and both finite and arbitrary tight undecidability shown here. Otto's undecidability proof uses a higher-dimensional μ-calculus. No claim of the first non-FMP or undecidable subframe logic in general is made; a targeted search found no earlier exact instance of this combination. The index-two case is not settled. In the same finitely axiomatized canonical subframe scope, index one cannot work: [Kudinov–Shapirovsky Theorem 39](https://arxiv.org/pdf/2401.00457#page=18) gives the finite model property over wK4. Enumerating proofs and finite countermodels in parallel therefore decides such a logic, and finite satisfiability agrees with arbitrary satisfiability. Thus the least index in the scope under consideration is either two or three.
