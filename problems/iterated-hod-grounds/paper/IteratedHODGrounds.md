# Successor iterates of HOD are grounds in the first prong of the contingent HOD dichotomy

## Questions and scope

Joel David Hamkins and Bokai Yao, *The Contingent HOD Dichotomy*, [arXiv:2611.19573v1](https://arxiv.org/pdf/2611.19573v1), §13, pp. 24–25, ask in Question 18 whether every successor iterate HOD^{α+1} is a ground under the assumption ◇(V=HOD), and in Question 19 whether the HOD iterations eventually stabilize in every world if, in addition, there is a bedrock.

Both of these questions have affirmative answers. More precisely, under the first-prong assumption, the iterates have a uniform presentation at *all* ordinal lengths; every limit iterate is a model of ZF, and every successor iterate is a ZFC ground of the original universe. With a bedrock, every such iteration in the generic multiverse stabilizes.

The other two clauses of Question 18 (coinitiality in the grounds and equality of their intersection with the mantle) cannot hold in general. The counterexample already follows from Hamkins–Yao's own Theorem 15, which constructs a bottomless model of V=HOD. In it every iterate is the whole universe, there are proper grounds, and the mantle is properly smaller. These two observations are not additional new results here. The subsequent unnumbered question whether **all limit iterates** are ZF-grounds is not answered by the argument below: being a ZF inner model containing a ZFC ground does not by itself imply being a ZF-ground.

## Background theorems used

We use these established results, with the terms indicated rather than silently assuming a choiceless intermediate model is a ground.

1. The first prong ◇(V=HOD) (set forcing can make V=HOD) is invariant in the ZFC generic multiverse, and is equivalent to HOD being an ordinary set-forcing ground. This is Hamkins–Yao, [Theorem 7](https://arxiv.org/pdf/2611.19573v1#page=15), especially (1), (2), (6)–(8).
2. ZFC intermediate model theorem: if A ⊆ B ⊆ A[G] are transitive ZFC models with the same ordinals and G is set-forcing generic over A, then B is a forcing extension of A and A[G] is a forcing extension of B. Moreover B can be realized by the restriction of G to a complete subalgebra of a complete Boolean algebra for the original forcing.
3. Grigorieff's intermediate model theorem for ZF, in the precise formulation of Toshimichi Usuba, *Geology of symmetric grounds*, [arXiv:1912.10246v3](https://arxiv.org/pdf/1912.10246v3#page=3), Theorem 2.2 (Theorem B of Grigorieff, *Intermediate submodels and generic extensions in set theory*, Ann. Math. 101 (1975), 447–490): if W is a set-forcing ground of V and N is a ZF inner model between W and V, then V is a generic extension of N iff N=W(X) for some X∈N. Here W(X) is the smallest transitive inner model of ZF containing W and X; explicitly W(X)=⋃_{β∈Ord}L(W_β∪{X}), where W_β=W∩V_β. For an arbitrary set parameter Y, L(Y) in this notation contains Y as a set (and hence its transitive closure); this is constructibility over a transitive set, not merely use of Y as a predicate on L.
4. Blass's SVC theorem, as stated in Usuba, [Theorem 3.14](https://arxiv.org/pdf/1912.10246v3#page=8): in ZF, AC is forceable by set forcing iff there is a set T such that every nonempty set X is a surjective image of T×δ for some ordinal δ. We only use this in a model already known to be a ZF-ground of a ZFC universe.
5. Uniform definability of ZFC grounds, Fuchs–Hamkins–Reitz, [*Set-theoretic geology*, Theorem 12](https://arxiv.org/abs/1107.4776), Ann. Pure Appl. Logic 166 (2015), 464–501: a single first-order formula φ(x,r) defines a family of grounds W_r in any ZFC universe, and every ground has some such parameter r.
6. Usuba's downward set-directed grounds theorem, *The downward directed grounds hypothesis and very large cardinals*, J. Math. Log. 17 (2017), 1750009, also stated in [Usuba, Theorem 5.3](https://arxiv.org/pdf/1912.10246v3#page=12): every set-indexed collection of ZFC grounds has a common ZFC ground contained in their intersection.

The main argument is a new use of the ZF intermediate model theorem. It does not use the assertion that an intersection of ZFC grounds is again an ordinary ground, and does not need to assert that all such intersections satisfy SVC.

## 1. An intermediate-model lemma

**Lemma.** Assume V satisfies ZFC and ◇(V=HOD). If W is a ZFC ground of V and M is any transitive ZF inner model of V containing W and all the ordinals, then HOD^M is a ZFC ground of V.

**Proof.** Write V=W[G], with G generic on a complete Boolean algebra B in W. By AC in W there is a bijection e:μ→B for some ordinal μ in W. Let S=P(μ)^M, the powerset of μ as computed by M, and set

    N = W(S).

This is a ZF inner model, W⊆N⊆M⊆V. Since S∈N, Grigorieff's theorem gives a set forcing Q∈N and generic H such that V=N[H]. In particular, N really is a ZF-ground of V, whether or not M is a ground.

**Claim 1.** N and M have exactly the same subsets of every ordinal.

Fix α∈Ord and A⊆α with A∈M. Take a W-name τ with τ^G=A. In W define f:α→B by

    f(ξ) = || check(ξ) ∈ τ ||_B.

The forcing theorem gives A=f^{-1}[G]. Consequently

    C = f[A] = G ∩ ran(f).

Both f and A are in M, so C∈M. The subset e^{-1}[C] of μ thus belongs to S, and hence to N. As e,f belong to W⊆N, N reconstructs C=e[e^{-1}[C]] and then A=f^{-1}[C]. Therefore P(α)^M⊆P(α)^N. The reverse inclusion follows from N⊆M. This proves the claim for every α.

**Claim 2.** N is a parameter-free definable inner class of M, and HOD^N⊆HOD^M.

Indeed, we show

    N = ⋃_{α∈Ord} L(P(α)^M).                                 (1)

For each α, the set P(α)^M equals P(α)^N by Claim 1. It belongs to N by the powerset axiom of N. Constructibility over a transitive set parameter is absolute between transitive inner models containing the parameter and all the ordinals: the transitive closure is absolute, and the recursive definability levels and their set-structure satisfaction predicates are absolute by induction. Hence every summand of the right side of (1) belongs to N in the sense of class containment.

Conversely, let x∈N. By the description of W(S) there is β with x∈L(W_β∪{S}). In W, AC gives an ordinal code for W_β as a set: well-order the transitive closure of {W_β}, record the membership relation on the corresponding ordinal, and include the distinguished point whose collapse is W_β. This pointed structure can be coded by a single set of ordinals a∈W. For instance, use ordinal-indexed coding of the labels and pairs, and extend the code's ordinal support to include the whole ordinal domain and distinguished point. Choose α large enough that a⊆α and μ≤α. Then a∈P(α)^M. The transitive ZF inner model L(P(α)^M) contains a, since it contains P(α)^M as a set; the ordinal decoding and Mostowski collapse recover W_β in it. The relation is externally well-founded and extensional, hence also well-founded and extensional in that inner model, and its transitive collapse is absolute. Moreover the same inner model recovers S by Separation:

    S = {u∈P(α)^M : u⊆μ}.

Thus L(W_β∪{S})⊆L(P(α)^M), and x lies in the right side of (1). This proves (1).

The right side of (1), evaluated in M, is definable there without parameters: quantify over α and the ordinal construction stages of constructibility over its internal powerset P(α). No ground index, no forcing algebra and no ordinal μ is used in that definition. Since N is parameter-free definable in M, any definition from ordinal parameters in N relativizes to such a definition in M. In particular hereditary ordinal definability in N implies hereditary ordinal definability in M (the transitive closure of a set of N is the same in both). This proves Claim 2.

**Claim 3.** HOD^N is a ZFC ground of V.

Because V=N[H] satisfies AC, AC is forceable over N (some condition of the forcing forces AC, or equivalently one can pass to the forcing below that condition). By Blass's theorem, N satisfies SVC. Choose β containing an SVC witness T in V_β^N and collapse V_β^N with

    P = Col(V_β^N) = {finite partial functions ω→V_β^N},

ordered by reverse inclusion, as defined in N. P is ordinal definable in N from β. It is weakly homogeneous in N: a permutation of ω moving the finite domain of one condition off the finite domain of another induces an automorphism making their images compatible. This uses no Choice.

Force over V with this P and let K be P-generic over V. In N[K] the generic union is a surjection ω→V_β^N, by the usual dense domain and range requirements; in particular the witness T becomes well-orderable. Every set of N is a surjective image in N of T×δ for some δ, and so becomes well-orderable in N[K]. The same holds for every set of N[K]: if σ is a name for a set, the set of immediate subnames appearing in σ belongs to N, becomes well-orderable, and its relevant subset in N[K] maps onto σ^K by evaluation. (The empty set needs no such argument.) Thus N[K] satisfies ZFC.

Since H is Q-generic over N and K is P-generic over N[H], the standard set-forcing product lemma applied to Q×P over N gives

    V[K] = N[H][K] = N[K][H],

where H is Q-generic over N[K]. This is the product with the *constant* ground poset P∈N, not a claim about some arbitrary forcing newly defined in V. The generic product and interchange argument holds for set forcing in ZF. Therefore N[K] is an ordinary ZFC ground of the ZFC universe V[K].

V[K] is a set-forcing extension of V. By the first-prong equivalence and its invariance (background theorem 1), N[K] lies in the first prong. Hence HOD^{N[K]} is a ZFC ground of N[K].

We now have the important containment

    HOD^{N[K]} ⊆ HOD^N.                                     (2)

Here weak homogeneity and ordinal definability of P are used in N even if N lacks AC. To verify (2), let a⊆γ be ordinal definable in N[K]. Choose an ordinal-parameter definition of a there. For every ξ<γ the sentence stating membership of ξ in the uniquely defined set is decided by the top Boolean value (weak homogeneity makes incompatible truth decisions impossible, since automorphisms fix check ordinals). Likewise existence and uniqueness are forced. Thus a is defined in N by the forcing relation and the ordinal parameters. The forcing relation is definable for set forcing over ZF, and P itself is ordinal definable; a is ordinal definable in N. For general x∈HOD^{N[K]}, take an ordinal-definable set-of-ordinals code for the pointed transitive closure of {x}, using the canonical definable global wellorder of HOD^{N[K]}. This code is ordinal definable in N[K] because x is, hence ordinal definable in N by the preceding argument. The absolute decoding and transitive collapse recover x in HOD^N. Explicitly, each point of the collapse is definable from the code and an ordinal index, so all members of its transitive closure are also ordinal definable in N. This establishes (2).

All three models HOD^{N[K]}, HOD^N, N[K] satisfy ZFC. By (2) and the ZFC intermediate model theorem, HOD^N is a ZFC ground of N[K]. Composition of set forcings makes HOD^N a ZFC ground of V[K]. Finally HOD^N⊆V⊆V[K], with V a ZFC intermediate model, so the same intermediate model theorem makes HOD^N a ZFC ground of V. This proves Claim 3.

To finish, HOD^N⊆HOD^M⊆V by Claim 2, and HOD^M satisfies ZFC (the standard HOD theorem in the ZF model M). Applying the ZFC intermediate model theorem once more, to the extension of Claim 3, makes HOD^M a ZFC ground of V. ■

## 2. A uniform iteration, without assuming Choice at limits

Write K_0=V, K_{α+1}=HOD^{K_α}, and K_λ=⋂_{α<λ}K_α at nonzero limits. This notation by itself need not give a uniformly definable class sequence or guarantee that a limit model is ZF. We supply both points.

### 2.1. Total first-order code recursion

In any ZFC ambient universe U, use the uniform ground predicate φ(x,r) of background theorem 5. For every ordinal length η+1 construct a sequence of set codes c_α, α≤η, by ordinary first-order transfinite recursion as follows. A zero or successor stage has a nonempty code exactly when its target class is represented by a ground. Its code then consists of **all** the indices r of least possible rank representing that target class. This is a unique nonempty set, because ground equality is a first-order property and these indices lie in one fixed rank level. The empty code marks failure at any zero or successor stage; at a nonzero limit stage it is instead a marker, requiring no ground representation. Once failure occurs at zero or a successor stage, all future codes are empty. The following definitions concern a history with no earlier failure.

* The target of stage 0 is U, which is a ground of itself.
* At a successor α=β+1, recover K_β from the history. If β is zero or a successor, K_β is the class defined by any index in c_β (equivalently the union of the classes indexed by c_β). If β is a nonzero limit, it is the intersection of the classes indexed by the earlier zero and successor stages. The target of stage α is the hereditary-OD class computed from this K_β, as described immediately below. If no ground represents this target, use the failure marker.
* At a nonzero limit, store the empty marker; the represented class is the intersection of the earlier zero and successor classes.

The hereditary-OD operation here has a uniform first-order implementation for a definable transitive class K containing all ordinals, even before knowing whether K satisfies ZF. Use the formula that x is uniquely definable in some set structure (K∩V_θ,∈) from a finite tuple of ordinal parameters of that structure, and require this of every member of TC({x}). This is a fixed first-order construction of the class from the predicate for K, using satisfaction only for a *set* structure. If K satisfies ZF, it agrees with HOD^K: reflection takes ordinal definitions in K to sufficiently large rank segments, and definitions in a rank segment of K give definitions in K using the extra ordinal θ. If K were not ZF, the implementation would still be a first-order operation available for the code recursion; it does not invoke a satisfaction predicate for a proper class.

The predecessor class predicates in these rules are uniform formulas with the set history as a parameter, whether an individual ground index or a quantified intersection over codes is used. Thus the rule from a set history to its next code is first-order definable, total (including failure), and single-valued. Ordinary transfinite recursion in U applies, rather than any assumption of elementary transfinite recursion for classes. The set histories for different lengths are compatible by uniqueness. Existence of such a history of length α+1 therefore gives a single first-order formula in U describing the represented class at α, for every α before failure.

Up to failure, these represented classes are transitive, contain all ordinals and are descending: the hereditary-OD target is a subclass of its predecessor, and nonzero limits intersect earlier classes. In computing such intersections it suffices to use zero and successor stages, because those classes are cofinal in every nonzero limit sequence and the classes are nested.

### 2.2. Limit classes satisfy ZF

Let U=V for the principal iteration. Suppose λ is a nonzero limit and no stage below λ failed. Then every earlier zero or successor K_i is a ZFC ground of V. Put

    M = K_λ = ⋂_{i<λ, i=0 or i successor} K_i.

We first show that **this same class M is definable inside each of the ZFC grounds K_i** appearing in the intersection. This is stronger than merely being definable in V, and it is what is needed for ZF at the limit.

Fix one such i. Work inside K_i, a ZFC universe, and run the very same total first-order code recursion of §2.1 through ordinal length θ, where i+θ=λ. (The order type θ of [i,λ) has this property and is a nonzero limit.) We claim that this internal run, at each τ≤θ, represents the same actual class as K_{i+τ}, and has no failure.

At τ=0 this is immediate. Suppose τ is a successor, τ≤θ. By induction the two runs have the same actual predecessor class. The hereditary-OD operations in the two ambient universes V and K_i on that class agree: every relevant rank segment is definable as a set in both universes by their respective history, these are the same sets because their represented class is the same, and satisfaction for these set structures and their transitive closures is absolute. Thus the internal target is exactly the actual K_{i+τ}. Since i+τ<λ, this is a ZFC ground of V and a subclass of K_i. The ZFC intermediate model theorem shows that it is a ground of K_i, so the internal run has a nonempty code for it.

If τ is a nonzero limit, the earlier internal classes already agree with the corresponding tail of the V-run by induction. Ordinal addition is continuous in its right argument; this tail is cofinal below i+τ. By nestedness, dropping the earlier initial segment or the intervening limit stages does not change the intersection. Thus the internal limit class agrees with K_{i+τ} as well. This proves the claim. In particular, K_i has a definition of M using its own history (equivalently the ordinal θ and the uniform first-order recursion). It is not necessary for a chosen sequence of V-ground indices to belong to K_i.

It follows that M satisfies ZF. Transitivity and all the ordinals give Extensionality, Foundation, Infinity, Pairing and Union by intersection. For Powerset, if x∈M then inside any K_i the set

    {y∈P^{K_i}(x) : y∈M}

exists by Separation using the internal definition of M. Its actual elements are precisely the subsets of x which belong to M, so every K_i constructs exactly the same set. This set therefore belongs to M. For Separation and Replacement, fix any instance of the ZF scheme and parameters from M. Relativize the finite formula of the instance to the definition of M in each K_i. The resulting statements have the same actual truth in every K_i, since all quantifiers, once relativized, range over the very same actual class M. The corresponding subset or functional image exists in K_i by its Separation or Replacement. It is the same set in every K_i and hence belongs to M. This proves the schemes in M. The Empty Set axiom is inherited, and thus all axioms of ZF hold. We do not assert AC at the limit.

## 3. No successor failure: the answer to Question 18

Assume V satisfies ZFC and ◇(V=HOD). If any failure in the recursion of §2.1 exists, choose the least failed stage α; the code at zero cannot fail, and a limit marker is not a failure. Write α=β+1.

If β is zero or a successor, then K_β is a ZFC ground of V and contains a ZFC ground of V, namely itself.

If β is a nonzero limit, §2.2 shows that K_β is a ZF inner model. Take the set of all ground indices in the earlier zero and successor codes, available as a set from the history through β. Usuba's downward set-directed grounds theorem gives a ZFC ground W of V lying in the intersection of all those indexed grounds. Hence W⊆K_β. This application of the theorem needs only a set-indexed family and does not require Choice in K_β.

In both cases, the lemma of §1 applies to M=K_β and shows that HOD^{K_β} is a ZFC ground of V. Since K_β satisfies ZF, the hereditary-OD operation of §2.1 has precisely this target. The uniform ground enumeration therefore provides an index, so c_α cannot fail. Contradiction.

There is no failure. For every ordinal α we obtain the actual iterates, and every K_{α+1}=HOD^{α+1} is a ZFC ground of V. Every nonzero limit iterate is ZF by §2.2. The set histories give a uniform first-order presentation through every ordinal length in the sense requested on pp. 23–24 of Hamkins–Yao, indeed a single defining formula for the class indexed by all ordinals. This establishes the first clause of Question 18.

For completeness, the second and third clauses of Question 18 have negative answers in general: in the bottomless model of V=HOD from Hamkins–Yao's Theorem 15, this entire iteration is constant V, while V has proper grounds. Such an iteration cannot be coinitial in these grounds, and their intersection (the mantle) is properly smaller than the intersection V of the iterates. As stated above, that is a direct observation from the source, not a claim of a new construction.

## 4. Stabilization with a bedrock: the answer to Question 19

Suppose additionally that V has a bedrock R, that is, a minimal ZFC ground. It is contained in every ZFC ground U of V: Usuba gives a common ZFC ground D of V below R and U, and the ZFC intermediate model theorem makes D a ground of R. Minimality forces D=R.

Take a fixed forcing representation V=R[J] by a complete Boolean algebra B∈R. The intermediate model theorem represents each ZFC ground U of V (all of them contain R) by a complete subalgebra of B and the restriction of J. Hence there are only set-many different ZFC grounds of V, with cardinality at most |P(B)| as computed in V. Formally, if there were a well-ordered family of pairwise distinct grounds indexed by an ordinal larger than this cardinality, the uniform ground definitions and a well-ordering in V of P(B) would allow selection of the least representing subalgebra for each index, giving an impossible injection into P(B).

By §3 all successor iterates are such grounds. If there were no equality K_α=K_{α+1}, successive terms would all be strictly descending, and the successor iterates would be pairwise different over a set-length sequence exceeding |P(B)|. Thus an equality must occur. At its first occurrence the common model is fixed by its own HOD operation; at all subsequent successors and limits the iteration remains constant, by nesting and the definitions. This proves stabilization in V.

It proves stabilization in **every ZFC world of the generic multiverse**, not merely in V. First-prong membership is invariant by Theorem 7 of Hamkins–Yao. Also R remains a bedrock under any finite chain of taking ZFC grounds and set-forcing extensions: taking an extension preserves R as a ground by transitivity; when passing to a ground U of a world above R, downward directedness gives a common ground D below R and U, which is a ground of R by the ZFC intermediate model theorem and hence must equal R. So R is a ground of U as well, again by the intermediate model theorem. Its minimality is intrinsic to R (R has no proper grounds). Therefore each world is in the first prong and has a bedrock, so the stabilization argument applies there. This answers Question 19 affirmatively. ■

## Remarks on novelty and dependencies

The hard step is §1, which avoids treating an arbitrary choiceless limit intersection as a forcing ground. Instead, the single-set-generated intermediate model W(P(μ)^M) captures exactly the ordinal subsets of the limit model; it is a genuine ZF-ground of V by Grigorieff's theorem and parameter-free definable in M. A homogeneous ordinal-definable collapse restores Choice in that smaller model, allowing the first-prong theorem to apply only to actual ZFC worlds. The HOD inclusions and ordinary ZFC intermediate model theorem then transfer the ground property all the way back to HOD^M. Thus no assertion about the forceability of AC over the original limit M is needed. Karagila's [*Approaching a Bristol model*, Corollary 9.2](https://doi.org/10.1017/bsl.2025.10126) uses the analogous class $L(\mathcal{P}(\mathrm{Ord}))^M$ in the specific Bristol model to recover a genuine symmetric extension of the original ground; this is useful background for Claim 2. The argument above applies to arbitrary ZF intermediates over a ZFC set-forcing ground via the Boolean-value coding in Claim 1. Hamkins–Yao's Theorem 17 already supplies the strategy of indexing successor grounds. The absolute relative-tail recursion strengthens that strategy to establish ZF for the limit M before §1 is used.

This is a paper proof drawing on the established theorems listed above, not a machine-checked Lean proof. It does not answer the separate post-Question-18 request about all limit iterates being ZF-grounds, and does not settle Question 20.


**Prior-art check (2026-12-27):** the original arXiv version still lists Questions 18 and 19; targeted web, WRS and aiXiv searches did not identify an answer to the successor-ground problem. Hexagon's public site search for `Contingent HOD Dichotomy`, `iterated HOD` and `Hamkins` returned no matching works. This is not a guarantee of priority. Independently AI-reviewed candidate paper proof, not human referee review.
