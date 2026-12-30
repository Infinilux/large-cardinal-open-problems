# An undecidable finitely axiomatized canonical 3-transitive subframe logic

**Status:** Complete candidate proof, checked within the project and awaiting external review. This lowers the reachability bound of the [four-step proof](KudinovShapirovskyP3UndecidableGrid.md), not counted as a separate open problem.

**Strengthening of the negative answer to Problem 3** of Kudinov and Shapirovsky, *Two Types of Filtrations for wK4 and Its Relatives*, Studia Logica, [DOI 10.1007/s11225-025-10207-8](https://doi.org/10.1007/s11225-025-10207-8), [arXiv:2401.00457 §5](https://arxiv.org/pdf/2401.00457v4#page=20). There is a **fixed** normal unimodal logic, axiomatized over `K` by four formulas, with all these properties:

* It is canonical, and its validating frames are strongly 3-transitive and closed under induced subframes. Their class is definable by one universal first-order sentence with equality.
* Local satisfiability is co-recursively-enumerable complete; local finite satisfiability is recursively-enumerable complete. The sets of formulas having a finite model, having only infinite models, or having no model are pairwise recursively inseparable. Having a model but no finite model is co-recursively-enumerable complete.

Section 6 gives the same bounds for closed formulas. Section 7 proves them for a second fixed canonical logic with an equality-free universal frame condition. The complexity statements are for fixed logics. The construction does not address the least 3-transitive induced-subframe-hereditary logic; the minimum over our effective class is either 2 or 3.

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

Otto's Definition 3.4(iii) uses eventual coordinate periods on the quadrant, each with a threshold uniform in the other coordinate. Translate beyond both thresholds and repeat the resulting rectangular period block in both directions. Every seam is legal by the two period equations. Restricting a periodic plane tiling to the quadrant gives the converse, with periods doubled if necessary. The edge-coloured squares of Gurevich–Koryakov are instances of our adjacency tables by matching opposite sides, preserving all three outcome classes. In particular a tile set admitting only aperiodic tilings gives a concrete separation scheme for FMP. Its translated formula has a model in the class, whereas every finite frame validating the logic validates the negation.

## 5. Canonicity and a universal first-order definition

In any induced subframe, any specified **true** occurrence of a role admits a finite set of witness points that preserves it on further restriction. Keep both chosen successors for the group and the individual role, and paths certifying every positive test in their γ formulas; this includes the positive part of each exact-height test. The negative tests are all prohibitions on paths of fixed length at these same points. They stay true on restriction. This argument is syntactic and works for the closed role formulas on arbitrary frames; it does not require the marker construction.

Consequently every failure of membership in `C` has a bounded-size finite witness. Some induced subframe violates one of the four base conditions, and one can keep either the length-four path with its absent shortcuts, the two distinct guarded target witnesses for a functionality failure, or the two guarded paths in opposite orders with unequal endpoints. Keep the finite role-witness sets from the preceding paragraph for all guards in the two latter cases. A constant bound on the size is uniform because the four formulas and all role codes are fixed. Thus there are only finitely many isomorphism types of forbidden induced finite graphs of that bounded size; forbidding their complete signed edge diagrams gives one universal first-order sentence with equality defining `C`. This does not assert equivalence to a universal **Horn** sentence, nor elimination of equality.

Here is an explicit bound for this finite obstruction argument. At a root satisfying γ_i the guarded positive path through its i-th vertex already supplies the nine edges for the positive part of Ht₉. The side test needs at most 8−i further edges from that vertex. Thus at most 18 vertices including the root suffice for γ_i, and at most 36 additional vertices suffice for a true role at a specified point. The two length-four paths witnessing failed commutation together use at most nine vertices and ten role occurrences. Count the initial guard twice since distinct roles can overlap in an arbitrary frame. The two shorter paths for failed functionality need at most five vertices and six occurrences. Hence **369 vertices** suffice in every case, including the five-vertex shortcut test. For each excluded diagram, negate the conjunction of its pairwise inequalities and its full list of positive and negative edge atoms, then universally close. In particular the defining sentence can use equality only positively.

For canonicity, take the canonical frame of the finitely axiomatized `L`. Its Stone space has a compact clopen formula base, and canonical `R` is a closed relation: if `x↛y`, there is `□ψ∈x`, `¬ψ∈y`, giving a clopen nonedge rectangle. If this frame were not in `C`, the finite witness just proved provides a finite induced subframe `X` with the requisite structural failure of one of the four basic properties. Choose pairwise disjoint clopen neighborhoods `U_u` of every `u∈X`, shrinking them for each nonedge pair `(u,v)∈X²` so that there is no edge from `U_u` to `U_v`. If `u=v`, intersect both sides of the nonedge rectangle. The clopen set `W=⋃U_u` projects by `U_u↦u` homomorphically to `X` and contains `X` as an induced subset. All original positive witness paths are still present, and every forbidden path-length test at an original witness point stays true because any counterexample path would project to `X`. In the functionality and commutation failures the distinct respective endpoints and their guarded paths stay present. In the strong 3-transitivity failure the offending path remains and a short replacement path would project to a forbidden short path in `X`. Thus `W` has the same failure.

The failure on `W` now has a clopen propositional countervaluation. For functionality or commutation separate the two endpoints by a clopen set. For failure of strong 3-transitivity choose a clopen containing the path endpoint and missing all shortenings' endpoints; `⋃_{i=1}³ R_W^i(x)` is closed, since `W` is compact and `R_W` is closed. The set `W` and the chosen clopen valuation are each defined by a formula, because compactness makes any clopen a finite union of formula basics. Substitute these two formulas for the guard `b` and the test atom `p` in the relevant relativized axiom. Relativized semantics would falsify this instance in the canonical model, contrary to its truth lemma. This proves canonicity, and thus `L=Log(C)`.

## 6. Eliminating all tile variables

**Refinement.** All three recursive inseparability statements and the completeness bounds of §4 hold on the **variable-free fragment** of the very same logic. We use the unimodal language with Boolean constants. The single reduction can still be polynomial in the explicit adjacency tables. The modal depth for $n\ge 1$ tiles is at most $\log_2^*n+O(1)$, with all abbreviations expanded.

The issue is preserving the frame axioms under arbitrary deletions when extra points carry tile information. For example, arbitrarily long transitive chains can pass several of the exact-height tests of §1 at the same vertex. Instead use reflexive points over very short terminal chains.

### A finite transitive frame of labels

Start with six code points, one for each $j=0,\ldots,5$. Point $j$ has a loop and sees all points of a private strict finite chain of height $j$ ($j+1$ points, with the strict transitive order directed towards the end). There are no other edges at this stage. These six points, excluding the chains, form level zero. Given a level of $m$ code points, the next level has one new code point for each subset of size $\lfloor m/2\rfloor$ of this level. Each new point sees itself, the selected points and all their successors. There are no other arrows. Stop at the first level $r$ large enough for $n$ labels. If $r>0$ keep just the first $n$ subsets in lexicographic order at this last step. Arrows among the added points, including terminal chains, form a transitive relation. No such point sees any point of the old frame.

Assign distinct top-level points $a(t)$ to the tiles. In a tiled model of §3 each edge world sees the entire added frame. Each state sees every added point below the top level (including all terminal chains) and precisely the top point for its own tile. Leave every old edge unchanged.

After any deletion, each surviving code point still has its loop. Every surviving terminal-chain point has height at most five. Thus no new point satisfies any $\gamma_i$, and none sees a marker root. The argument of §3 for the six roles, functionality and conditional commutation is unchanged. A surviving core point sees any retained lower point directly. A top point is directly visible from every edge world. From a state it takes at most two steps via the state clique if a state seeing that top point survives. Otherwise reachability requires a surviving incidence into the edge clique, reached in at most two steps, and then one more step suffices. Inside the added part transitivity survives restriction. No path can return from that part. This verifies **every** induced restriction, so the augmented frames belong to $C$.

### Reading the labels

For the full augmented frames use the closed tests

$$Z=\Diamond^{10}\top\land\neg\Diamond\mathrm{Ht}_8,\qquad
Q_j=\Diamond\mathrm{Ht}_j\land\neg\Diamond\mathrm{Ht}_{j+1}.$$

Exactly the code points pass $Z$. Every core point sees an original height-eight nonroot, while original marker points and terminal-chain points have no path of length ten. A code point has a loop and sees no height-eight point. The level-zero tests are

$$C^0_j=Z\land Q_j\land\Box(Z\to Q_j).$$

Each base point sees exactly the finite heights from zero through its own index and no other code point. Every higher code point sees at least two different base points, so cannot satisfy the box for any one index.

For each retained subset $A$ of level $k$, let

$$C^{k+1}_A=Z\ \land\
\bigwedge_{a\in A}\Diamond C^k_a\ \land\
\bigwedge_{a\text{ at level }k,\ a\notin A}\neg\Diamond C^k_a.$$

Inductively this singles out precisely its code point. Levels below $k$ see no point of level $k$, and a point at level $k$ sees only itself there. At level $k+1$ the test specifies the exact subset. Every higher point sees at least two distinct points of level $k+1$. Their same-size, different subsets have union strictly larger than $A$, and transitivity exposes that union. This proves the induction even for a truncated last level.

Replace each $p_t$ in $\varphi_T$ by $\Diamond C^r_{a(t)}$. The positive constructions on the quadrant and the finite torus now satisfy this one closed formula. Conversely, on **any** frame interpret $p_t$ by the truth set of its replacement. The substitution lemma gives the old formula, so §4 still extracts a tiling, periodic in the finite case. Send the empty tile set to $\bot$. This proves both equivalences and all the lower bounds. The upper bounds restrict to the decidable syntax of closed formulas.

### Size and depth

Let $m_0=6$ and $m_{i+1}=\binom{m_i}{\lfloor m_i/2\rfloor}$ before truncation. The middle coefficient is at least $2^{m_i}/(m_i+1)\ge 2^{m_i/2}$. With $t_0=1$ and $t_{i+1}=2^{t_i}$, induction gives $m_i\ge 2t_i+4$, so $r\le\min\{i:n\le t_i\}=\log_2^*n$. Each level adds one modal step. All other depth costs are constant. Moreover $m_1=20$, and $m_{i+1}\ge m_i^2$ for $i\ge1$ since $2^{m/2}\ge m^2$ for $m\ge20$. Thus for $r>0$ the product $m_0\cdots m_{r-1}$ is at most $6m_{r-1}^2$, with $m_{r-1}<n$. Expanded formula size grows by a factor at most a constant times $m_i$ at level $i+1$, hence is polynomial even without sharing subformulas. The final list can be generated up to its first $n$ subsets without enumerating the remaining ones.

For comparison, at modal depth zero all pointed frames have the same closed theory. At depth $i+1$ the set of depth-$i$ theories of successors determines the closed theory by induction on formulas. Thus there are at most $t_i$ closed depth-$i$ types. Distinguishing $n$ labels by such tests requires depth at least $\log_2^*n$. This lower bound concerns label tests only.

## 7. A canonical companion with an equality-free universal frame condition

The same closed formulas give a second refinement. There is a fixed, finitely axiomatized canonical logic whose validating frames are defined by a **universal sentence in the single relation $R$ without equality**. The frames are hereditary and strongly 3-transitive, with index exactly three. Both arbitrary and finite satisfiability agree with those of §2 on **every closed formula**, so all the complexity conclusions hold here too.

The use of twins to eliminate equality has a precedent in [Michaliszyn, §3.6, Lemma 9](https://arxiv.org/pdf/2611.11199v1#page=12), where both incoming and outgoing neighbourhoods are compared. We only compare successors. This permits an ordinary forward modal axiomatization. It requires a bounded morphism argument, since incoming arrows need not be constant on the equivalence classes.

### Axioms and quotient

Keep the relativized shortening axiom of §2. For each pair of programs

$$(H,H),\quad (V,V),\quad (H;V,V;H),\quad (V;H,H;V)$$

add the formula

$$b\to(\langle P\rangle_b\Diamond p\ \to\ [Q]_b\Diamond p).$$

Here $\langle P\rangle_b$ navigates in the induced $b$-set, including all tests inside the program. More precisely, relativize $\langle P\rangle q$ with $q$ a fresh placeholder, then substitute $\Diamond p$ for $q$. Use the dual for the box. The final diamond is evaluated in the **ambient frame**, even if its target lies outside the $b$-set.

Let $C'$ denote the validating frames. On every induced subset require shortening as before. At a common source require the endpoints of the displayed pairs of paths in that subset to have the same ambient successor sets. These are the exact frame conditions. A singleton valuation of $p$ detects a successor of one endpoint missing at the other. The two orders for mixed paths supply both inclusions. These conditions are hereditary, since passing to a subframe simply restricts the already equal successor sets for paths tested in any smaller subset. Also $C\subseteq C'$. In particular the four-point example of §3 still excludes index two.

For $F\in C'$ identify points exactly when their full successor sets are equal. Put an arrow between two classes when some representatives have an arrow. The projection is a surjective bounded morphism. In fact any representative of the source can reach the same witnessing target. This remains true on the preimage of any induced subset of the quotient. Hence closed tests in this subset lift and descend by formula induction. In particular, two guarded paths in the subset with the same source lift from one chosen representative in its preimage. Their endpoints have equal **ambient** successor sets by the axioms whenever the pair is one of the displayed pairs, so they represent one quotient point. The shortening condition likewise descends by lifting a path and projecting its shortening. Thus the quotient lies in $C$. Projection preserves truth of closed formulas, and preserves finiteness. Together with inclusion this gives both asserted equivalences. Propositional valuations on different points of a fibre need not agree.

### Universal definition and canonicity

A failure has the witness of §5 with at most one extra vertex $z$ separating the endpoints' successor sets. The selected subset $Y$ for the path tests has at most 369 points, and $X=Y\cup\{z\}$ has at most **370**. For a shortening failure take $X=Y$. Keep the complete signed $R$-diagram of $X$ and forbid it by universal closure of its negation, omitting all distinctness requirements. There are finitely many diagrams to forbid. Even if an assignment identifies variables, the map onto its induced image preserves and reflects each edge. On $Y$ it is a surjective bounded morphism onto the image of $Y$, so it preserves the closed guards. The edge and nonedge to the image of $z$ still distinguish the endpoints. A forbidden short path in the image of $Y$ would lift using reflection of edges between any representatives, including the specified endpoints. Thus a realized diagram always yields an actual failure. The conjunction is the required universal sentence.

In the canonical frame use the disjoint clopen neighbourhoods $U_u$ of §5 for all of $X$, excluding every nonedge rectangle. Interpret $b$ by the union for $u\in Y$ only. Projection still preserves the negative path tests in this union, and all positive witnesses are retained at their original points. For an endpoint failure interpret $p$ by $U_z$. One endpoint sees $z$ and the other misses all of $U_z$, also when $z$ was outside $Y$. The shortening failure uses the original clopen argument. Substitution and the truth lemma now exclude every failure. This proves canonicity. The proof and finite-model enumerations of §4 therefore apply to this companion, with hardness already on the closed fragment by §6.

## Prior art and scope

Zixuan He, [*A hereditary bounded-reachability class without the finite model property*, WRS-P009423 v1, 14 December 2026](https://worldresearchstate.com/research/papers/WRS-P009423/v/1/paper.pdf#page=2), Theorem 1, already gives the negative answer to Problem 3 at ordinary index bound 11. Each shortest path visits each of six reflexive cliques at most twice. In a guarded cone all six colours must occur, so mutual adjacency forces the assignment of colours to the cliques to be a permutation. Realization of all nine colour changes makes this permutation a rotation. The resulting return tests (5) hold on every frame validating the logic, and (6) would give an injection of a finite set of state points into a proper subset of itself. The paper leaves smaller bounds open on p. 5. We count no new solution of the unqualified problem. The [four-step construction](KudinovShapirovskyP3UndecidableGrid.md) and the present three-step construction strengthen the reachability bound and give additional conclusions about one fixed logic.

Michaliszyn–Otop, [*Elementary Modal Logics over Transitive Structures* (CSL 2013), Theorems 1–2](https://doi.org/10.4230/LIPIcs.CSL.2013.563), prove the contrasting positive decidability results when a universal first-order frame sentence implies **transitivity**. The present condition implies strong 3-transitivity but not transitivity. Jakub Michaliszyn, [*Decidability of Elementary Modal Logics is Undecidable*](https://arxiv.org/abs/2611.11199v1), studies the uniform question of deciding decidability from a universal frame condition. In [Lemma 7](https://arxiv.org/pdf/2611.11199v1#page=10) an induced horizontal row of the infinite grid has only loops and the forward horizontal steps, so that construction has no uniform reachability bound on induced subframes. Otto's undecidability proof uses a higher-dimensional μ-calculus. No claim of the first non-FMP or undecidable subframe logic in general is made; a targeted search found no earlier exact instance of this combination. The index-two case is not settled. In the same finitely axiomatized canonical subframe scope, index one cannot work: [Kudinov–Shapirovsky Theorem 39](https://arxiv.org/pdf/2401.00457v4#page=18) gives the finite model property over wK4. Enumerating proofs and finite countermodels in parallel therefore decides such a logic, and finite satisfiability agrees with arbitrary satisfiability. Thus the least index in the scope under consideration is either two or three.

[Jiewertz, arXiv:2612.24713v1, Corollary 6.5](https://arxiv.org/pdf/2612.24713v1#page=9) proves the finite model property for the class given just by positive-length shortening, in particular the first unrelativized axiom of §2 at bound three. This does not pass automatically to hereditary subclasses with additional axioms. The refinements in §§6–7 concern the same three-step construction and carry no separate priority or formalization claim.
