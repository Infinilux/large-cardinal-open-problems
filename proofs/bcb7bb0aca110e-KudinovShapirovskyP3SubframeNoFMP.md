# A finitely axiomatized canonical 4-transitive subframe logic without the finite model property

**Status:** Complete candidate paper proof, checked within the project; awaiting external review.

**Four-step strengthening of the known negative answer to Problem 3** of Andrey Kudinov and Ilya Shapirovsky, *Two Types of Filtrations for wK4 and Its Relatives*, Studia Logica, [DOI 10.1007/s11225-025-10207-8](https://doi.org/10.1007/s11225-025-10207-8), [arXiv:2401.00457, §5](https://arxiv.org/pdf/2401.00457v4#page=20). The question asks if the logic of every class of `m`-transitive frames closed under induced subframes has the finite model property. The answer is negative already at `m=4`, even for a modally definable class whose logic is finitely axiomatized and canonical. This does not settle the finite model property of the *least* `m`-transitive subframe-hereditary logic, or any smaller value of `m`.

Use `◇⁰θ=θ`, and boxes dual to diamonds. All relations below are defined in a single ordinary Kripke relation `R`, using closed modal formulas for roles. We call `R` strongly `4`-transitive here if `R⁵ ⊆ ⋃_{i=1}^4 R^i`. This implies the required `4`-transitivity, and gives `R* = ⋃_{i=0}^4 R^i` by repeatedly shortening the first five edges of any longer path.

## 1. Four stable role tests

For an integer `h≥0` let `H_h = ◇^h⊤ ∧ ¬◇^{h+1}⊤`, the assertion of exact maximum outgoing path length `h`. Use the four codes

```
c_A=(2,0,0),  c_B=(0,2,0),  c_E0=(1,1,0),  c_E1=(1,0,1).
```

For each code `c` make a rooted directed marker with spine `s₀→s₁→s₂→s₃→s₄`. For `i=0,1,2` with `c_i>0`, add a disjoint side path of length `c_i` from spine point `s_i`, with no other edges in the marker. The immediate successor on this side path has height `c_i−1`. All complete paths that leave the spine early have length below four from the root, since `i+c_i<4` for these codes. Define

```
G_c = H_4 ∧ ⋀_{i:c_i>0} ◇^i(◇^{4−i}⊤ ∧ ◇ H_{c_i−1}),
T_c = ◇G_c.
```

In any induced subframe of a frame whose markers have no outgoing edges other than their marker edges, only a marker root can satisfy `H_4` among marker vertices, and then its spine must all be present. Each inner guard `◇^{4−i}⊤` forces the point reached in `i` steps to be the actual spine point `s_i`, since any other such choice makes a complete path of length four impossible. The spine successor has height `3−i>c_i−1` for the displayed codes at positive coordinates, so a required `H_{c_i−1}` successor is a side successor. If a surviving marker of original code `d` satisfies `G_c`, then `d_i≥c_i` at every coordinate: deletion can only remove or shorten the side path. Because all four distinct codes have sum two, this implies `d=c`. Each entire marker realizes its exact code. This proves that deletion may erase the role of an owner, but cannot switch it to another role in the frame constructed below.

Write `A,B,E₀,E₁` for the four closed formulas `T_c`, and `D=A∨B`, `E=E₀∨E₁`. Define the following derived diamonds (`□_S,□_P` are their Boolean duals):

```
◇_S θ = (A ∧ ◇(E₀ ∧ ◇(B ∧ θ))) ∨ (B ∧ ◇(E₁ ∧ ◇(A ∧ θ))),
◇_P θ = (A ∧ ◇(E₁ ∧ ◇(B ∧ θ))) ∨ (B ∧ ◇(E₀ ∧ ◇(A ∧ θ))).
```

Under any frame these are existential modalities of actual binary relations `S,P`, since the guards contain no propositional variables. Both endpoints belong to `D`; their paths have length two under `R`.

## 2. Five hereditary axioms and an infinite frame satisfying them

Let the basic list `Σ` consist of these five single-modal formulas (all macros expanded), with `p` the displayed propositional variable:

```
◇⁵p → (◇p ∨ ◇²p ∨ ◇³p ∨ ◇⁴p),
◇_S p → □_S p,
◇_P p → □_P p,
(D ∧ p) → □(E → ◇(D ∧ p)),
(E ∧ p) → □(D → ◇(E ∧ p)).
```

These express, respectively, strong `4`-transitivity, functionality of `S`, functionality of `P`, reversibility of each `D`-to-`E` edge of `R`, and reversibility of each `E`-to-`D` edge. In particular the last two axioms express pointwise edge conditions, not just existence of an alternative reversed two-step path. To check the correspondence, use a singleton valuation at the origin for either reversibility condition, a valuation separating distinct successors for nonfunctionality, or the singleton at the path endpoint for failure of `4`-transitivity. The converse implications of the correspondences follow immediately from the semantics. When both reversibility clauses hold, each marked two-step path reverses along its *same* middle vertex, so `P=S^{-1}`, even if on some frames the different role formulas overlap.

For a fresh atom `h`, form `φ^h` recursively by replacing every diamond `◇ψ` by `◇(h∧ψ^h)`, commuting with Booleans and leaving atoms unchanged. The macros in `Σ` are expanded first. Write `Σ_rel={h→φ^h:φ∈Σ}`. Induction on formulas shows that a frame validates `Σ_rel` iff every induced subframe validates `Σ`: a valuation of `h` selects exactly the restricted vertex set, and every valuation on that subset has a full extension. Let `K_rel` be this frame class and `L` the finitely axiomatized normal logic `K+Σ_rel`. Its validating frames are exactly `K_rel`, which is induced-subframe-closed by construction.

Construct a countably infinite frame `F`. Its core consists of state vertices `a_i`, one per `i∈ℕ`, and gadget vertices `e_i`, one for the pair `i,i+1`. All state vertices form one complete directed clique with loops, and all gadget vertices a second such clique. Between the two sets the only edges are the symmetrically directed incidences between `e_i` and `a_i,a_{i+1}`. The intended role of `a_i` is `A` for even `i` and `B` for odd `i`; the role of `e_i` is `E₀` for even `i` and `E₁` for odd `i`. Attach to each core vertex exactly one private marker of its role's code. The only core vertex seeing that marker's root is its owner. Every core vertex has edges to all **nonroot** marker vertices (of all markers). Marker vertices never see core vertices, other markers, or any vertices other than their own directed marker successors.

In any induced subframe of `F`, core vertices still have loops and cannot satisfy `H_4`. Marker interior vertices have height below four, and no marker vertex has an edge to any marker root. Thus the formulas `T_c` hold only at surviving core vertices of their intended roles, by §1. At every surviving core vertex whose full marker remains, the corresponding role formula holds. Deleting worlds therefore only removes vertices, incidences, or valid role assignments, and the two derived relations are subsets of the successor on `ℕ` and its inverse, respectively. They are functional, and each actual incidence between `D` and `E` is symmetric because these two groups name distinct core cliques; within a clique no additional `D`–`E` edges were created. This verifies the four relational clauses of `Σ` in all induced subframes.

All induced subframes are strongly `4`-transitive. A path between core points stays in the core. For two points in one clique there is a direct edge, even if the endpoints coincide. If they belong to different cliques and are reachable, some incidence between the surviving cliques exists, and one can go through that incidence and at most one within-clique edge on either side, using at most three edges. To get from a core point to a marker root, the path must end by the owner's edge to that root; reaching the owner from the core takes at most three edges (or zero if already at the owner). Any surviving nonroot marker vertex is a direct successor of every retained core point. A path starting in a marker never leaves that marker and has length at most four. These cases cover every positively reachable pair, and prove the required path bound. It follows that `F∈K_rel`.

## 3. A sentence separating all finite frames of the logic

Consider the closed modal sentence

```
χ = D ∧ ¬◇_P⊤ ∧ ⋀_{i=0}^4 □^i(D → ◇_S⊤).
```

In `F`, each marker is intact, so `S(a_i,a_j)` exactly when `j=i+1`, and `P` is the reverse. Thus `χ` holds at `a₀`. Consequently `¬χ` is not provable in `L`, nor valid in `K_rel`.

Now suppose a world `x` in a **finite** frame in `K_rel` satisfies `χ`. That frame itself validates `Σ` by taking its full induced subframe. Take the finite set of `D`-points in the `R*`-cone of `x`. It contains `x`. It is closed under `S` because an `S` edge is an `R` path of length two and has a `D` endpoint. The conjunct with the boxes asserts seriality of `S` at all its points, since the cone is reached in at most four steps or zero steps. Functionality of `S` gives a total function on this finite set; functionality of `P=S^{-1}` makes the function injective. Hence it is surjective. But `x` has no `P`-successor, equivalently no `S`-predecessor, by the remaining conjunct. Contradiction. Therefore `¬χ` is valid in every finite frame of `L`, proving failure of its FMP. The same argument alone already shows that `Log(K_rel)` does not have the FMP. We next show `Log(K_rel)=L`.

## 4. Canonicity of the relative axioms

Let `M` be the canonical model of `L`; its worlds are maximal consistent theories. On their Stone space the truth sets of formulas are clopen and form a base, the space is compact, and canonical `R` is closed in its square: a nonedge `x↛y` has a formula `□ψ∈x` with `¬ψ∈y`, giving a rectangle of nonedges. We will show that every induced subframe of the underlying Kripke frame satisfies `Σ`, even those whose vertex set is not definable.

**Finite witnesses preserving true roles.** If a role `T_c` holds at a point in an induced subframe, choose a successor satisfying `G_c`, and keep finitely many paths witnessing all of the positive length requirements in `G_c`, including the paths at each requisite side successor. Every negative path-length assertion at its chosen point stays true on restricting to any subset containing these finite witnesses, since restriction only removes edges. Thus every true role occurring in a finite list of designated points has a finite support preserving it after restriction. This statement does not claim general preservation of formula truth. A failure of a condition in `Σ` can now be witnessed in a *finite* induced subframe `X`: keep the positive length-five path in the first case, two distinct actual guarded successor witnesses in a functionality case, or the direct edge and its correct endpoint roles in an incidence case. For needed true guards keep their finite supports as just described. An absent short path or direct reversed edge stays absent. Hence `X` still has the same structural failure.

**Enlarge the finite witness to a clopen restriction without repairing it.** For each `t∈X` choose a clopen neighborhood `U_t` containing `t`, pairwise disjoint, so that for every `(s,t)∈X²` with `s↛t`, there are no `R` edges from `U_s` to `U_t`. For each such ordered pair use a rectangle of nonedges and shrink the pertinent neighborhoods; for a repeated coordinate use the intersection of the two sides of its rectangle. Finitely many intersections, followed by clopen pair separation, give all neighborhoods simultaneously. Put `V=⋃_{t∈X}U_t`. The projection from `V` to `X` taking `U_t` to `t` is a graph homomorphism and fixes `X`. Any actual path previously chosen as a witness in `X` still exists in `V`. A prohibited path at one of the same chosen points would project to a prohibited path of the same length in `X`. In particular the negative modal length tests at the role witnesses remain true; their positive witness paths are retained. The same functionality failure, missing direct reversed edge, or absence of requisite short paths consequently holds in the induced subframe `V`.

**A clopen failure contradicts syntactic substitution.** Within the clopen `V`, the induced relation is closed on a compact space. Thus images of a single point under each finite power are closed (finite relational composition of closed relations on a compact space is closed). If one of the five elementary conditions fails on `V`, the corresponding modal formula is falsified by a *clopen* valuation of `p`: for functionality separate the two distinct successors; for failure of reversal include the source and exclude the entire closed successor set of the target; for the path condition include the path endpoint and exclude the finite union of the short-path successor sets of the source. Each such clopen in `V` is clopen in the whole canonical Stone space, since `V` is clopen. Compactness and the formula base express each clopen set by a single formula (a finite union of basic clopens). Use a formula defining `V` for `h` and one defining this valuation of `p` for `p`. By the truth lemma and relativization this would falsify a substitution instance of `h→φ^h` in the canonical model of `L`, impossible. Thus the hypothesized failure in any induced subframe never occurs. The canonical frame validates `Σ_rel` and belongs to `K_rel`. This proves canonicity and ordinary Kripke completeness of `L`; hence `L=Log(K_rel)`.

## Related results and limits

Fine's classical theorem concerns subframe logics over K4, not arbitrary fixed pretransitivity. Wolter's [1993 thesis](https://cgi.csc.liv.ac.uk/~frank/publ/Wolter_1993_PhD_Thesis.pdf#page=115) discusses non-FMP subframe logics and refers to a bimodal example; no claim of a first non-FMP subframe logic is made here. The later [Santschi–Vooijs selection theorem, AiML 2026](https://doi.org/10.4204/EPTCS.447.38) concerns extensions of wK4 with the stated cofinal heredity. The present frame does not satisfy wK4: for example, state `a₀` sees `e₀`, which sees another gadget `e₂`, but `a₀` does not see `e₂` and they are distinct. [Zixuan He, WRS-P009423 v1, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P009423/v/1/paper.pdf#page=2) gives an earlier negative answer at bound 11. The additional conclusions here concern bound four, finite axiomatization and canonicity. See the [three-step strengthening and comparison](KudinovShapirovskyP3ThreeStepCanonical.md#prior-art-and-scope) for the smaller bound and the distinction between results.
