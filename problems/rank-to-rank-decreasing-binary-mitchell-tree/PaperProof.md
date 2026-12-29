# An infinite binary Mitchell tree from one rank-to-rank extender

**Subsequent result:** [Every countable partial order occurs in the rank-to-rank Mitchell order](../rank-to-rank-universal-countable-mitchell-posets/PaperProof.md) answers both Questions 5.1 and 5.2 in full, in either orientation, and generalizes this earlier scoped proof. This earlier manuscript is retained as a proof ingredient and is not separately counted.

**Candidate research proof (scoped decreasing-orientation theorem; not counted as unqualified resolution of Question 5.1).** Source: Omer Ben-Neria and Sandra Müller, *Infinite decreasing chains in the Mitchell order*, Archive for Mathematical Logic 60 (2021), 771–781, [DOI 10.1007/s00153-021-00762-x](https://doi.org/10.1007/s00153-021-00762-x), [published PDF, §5, Question 5.1](https://d-nb.info/1231684151/34#page=10), [author manuscript p. 10](https://math.huji.ac.il/~omerbn/MitchellOrderRankToRank.pdf#page=10), [arXiv:1908.10224v3](https://arxiv.org/abs/1908.10224v3). We answer the binary-tree question in the ill-founded orientation that motivates their article: the forcing/tree extension order, with a proper extension **below** its initial segment. The precise equivalence is displayed below so no tree-order convention is implicit. In particular their published Lemma 2.2 orders finite approximation trees by shorter initial segment below longer extension, so the opposite, well-founded prefix interpretation of Question 5.1 cannot be identified with our theorem without an explicit choice of orientation. We leave that opposite orientation open and do not claim an unqualified resolution of the original wording. The general countable-tree Question 5.2, which may include nodes at transfinite height, is not claimed.

A crucial input is the alternating-interval definability gaps from Andrew D. Brooke-Taylor, Scott Cramer, and Sheila K. Miller Edwards, *A free two-generated left distributive algebra of elementary embeddings*, [arXiv:2508.02244v1](https://arxiv.org/pdf/2508.02244v1), especially Proposition 14, Proposition 19 and Theorem 23. Their theorem concerns disjoint iterated ranges under the left-distributive application operation, not the Mitchell order. The new step below propagates their definability gaps through **arbitrary finite actual Mitchell descents**, even though one graph in an extender ultrapower need not be in the direct image of the extender embedding. This requires treating finite extender seeds, not just images. It yields permanent cross-branch exclusion for the Mitchell tree.

## 1. Statement and preliminaries

**Theorem.** Suppose there is a rank-to-rank extender. Then there are a common height λ and distinct rank-to-rank extenders

    (E_s : s∈2^{<ω})

all of length λ such that, for all finite binary strings s,t,

    E_t ∈ Ult(V,E_s)   iff   s is a proper initial segment of t.      (1)

In particular, their induced Mitchell relation is transitive, strictly decreases along each infinite branch, and contains no extra edges between distinct branches.

Write `E_F` for the canonical length-λ extender of a suitable rank-into-rank self-embedding `f:V_λ→V_λ`, and `F=i_(E_F):V→M_F=Ult(V,E_F)` for the associated full extender embedding, whose restriction to `V_λ` is f. We will use lower-case letters f,g for the rank self-embeddings and upper-case F,G for their full extender embeddings. It is convenient to denote the canonical extender itself by `E(f)`, the associated model by `M_f`, and the full map by `J_f`. These are fixed once f is specified.

The standard rank-to-rank facts used here are:

* For a rank-to-rank extender of height λ, λ is a strong limit of cofinality ω and is the supremum of its critical sequence. Its full ultrapower embedding fixes λ, and its restriction to V_λ is a nontrivial elementary self-embedding.
* By the standard I2 / Σ¹₁ equivalence (Gaifman–Martin–Powell / Laver, e.g. Laver 1997, Theorem 1.3, also Alessandro Andretta and Vincenzo Dimonte, *The iterability hierarchy above I3*, [arXiv:1712.03877, Theorem 2.4](https://arxiv.org/abs/1712.03877)), the restriction of an I2 embedding is Σ¹₁-elementary in the second-order language of V_λ with the usual extension to V_(λ+1), and conversely any such self-embedding has an I2 extension. Thus an f as in that equivalence yields a well-founded canonical rank-to-rank extender E(f) of length λ. We will call these f the admissible self-embeddings. All of them have their critical sequence cofinal in λ.
* Every element x of M_f is represented as `J_f(F)(a)` for some finite ordinal seed `a⊂λ` and a V-function F with domain `[ν]^{|a|}` for some `ν<λ`. In the standard variable-domain presentation one can take the least ν with `a⊂f(ν)`. All such domains and seeds lie in V_λ. This is exactly the ordinary length-λ extender ultrapower presentation.

For clarity, the canonical extender can be obtained directly from the graph f and V_λ: for each finite a⊂λ and least ν with `a⊂f(ν)`, use the ultrafilter

    E(f)_a = {X⊆[ν]^{|a|} : a∈f(X)}.

Every such X is in V_λ. Thus a transitive inner model of ZFC containing f and all of V_λ contains E(f), by the identical set recursion. Conversely, deriving this canonical extender from an I2 extension of f gives a factor map from the extender ultrapower to the original target. The factor fixes all ordinals ≤λ: every ordinal below λ is a seed in its range, and both images of λ are λ. More explicitly, the factor sends the extender image of λ to λ, and fixing each predecessor implies this image is λ. Since λ is a strong limit of inaccessibles in the target, for every α<λ the extender model and target have surjections onto their respective V_α from some ordinal below λ, by elementarity of the factor. The factor is onto each such V_α (it fixes that ordinal domain pointwise), and induction on rank makes its restriction there the identity. It follows that the canonical extender contains the original V_λ in its ultrapower and its embedding restricts to the original f. These observations explain why we can use the set graphs to construct extenders without losing any of the I2 property.

When f is admissible, write

    c(f)=(crit(f), f(crit(f)), f^2(crit(f)), ...).

This is a cofinal ω-sequence in λ, and it lies in M_f: its full image under J_f is its tail, since J_f fixes ω, and prepending the original critical ordinal recovers it in M_f. We also need the following elementary transfer fact:

**Fact 1.** If E(g) is an element of a transitive inner model N of ZFC containing V_λ, then the entire graph g and its critical sequence c(g) belong to N.

To see this, fix any x∈V_λ and let A be a transitive set containing x of bounded rank below λ, for example the transitive closure of {x}. The transitive set `J_g(A)` is represented by the quotient of all pairs `(a,F)` with finite a⊂λ and F mapping the associated bounded support domain into A. This collection, the equivalence relation and the quotient membership can be formed in N from E(g), λ and A. Every individual a,F in this construction is of bounded rank below λ, and all ultrafilter comparisons are the same in N and V. Hence N forms the same quotient membership structure. It is well-founded and extensional in V (isomorphic to the transitive set J_g(A)), and its Mostowski collapse is absolute to N. The equivalence class of the constant x then yields precisely `J_g(x)=g(x)`. Replacement in N across all x∈V_λ reconstructs the whole set graph g. Ordinary ω-recursion there computes c(g). The argument does not require N to be closed under V-countable sequences. It also explains explicitly why, for the canonical λ-extenders being used, extender-membership and membership of the V_λ self-embedding graph are equivalent in such N.

Finally, the Mitchell relation on nontrivial length-λ extenders is irreflexive and has no two-cycle. This follows directly from Goldberg, *Rank-to-rank embeddings and Steel's conjecture*, [Theorems 5.7–5.8, Lemma 6.6](https://math.berkeley.edu/~goldberg/Papers/RankIntoRankEmbeddingsAndSteel%27sConjecture.pdf#page=11): two Mitchell-related λ-extenders are internally related, and any pair of such extenders has a common regular discontinuity point δ between their critical points and λ. The internal relation on extenders sharing such a discontinuity point is well-founded. Alternatively, a one- or two-cycle gives an infinite Mitchell-descending sequence with bounded critical points, contradicting his Theorem 6.7. We use this only to exclude reverse edges on comparable nodes.

## 2. A gap-propagation lemma for actual extender ultrapowers

When `0<θ<λ` is a limit ordinal and f:V_λ→V_λ is a self-embedding, define the bounded membership graph

    W_θ(f) = {(x,y)∈V_θ×V_θ : y∈f(x)}.

Here and below ordered pairs have the ordinary finite-rank coding. This is the weak intersection of an embedding with V_θ as in Brooke-Taylor–Cramer–Miller Edwards, Definition 20. It is in V_λ. It lets us recover exactly `f(x)∩V_θ` for each x∈V_θ, even when f(x) has rank above θ.

For f admissible and δ<λ inaccessible, let

    H_δ(f) = Def^{V_λ}(rng(f) ∪ V_δ),

where Def is the collection of elements uniquely first-order definable in the structure `(V_λ,∈)` from finitely many of the given parameters. This collection contains its generators and is closed under unique definability from its own finitely many members, by substitution of their defining formulas. No global satisfaction predicate as an element of V_λ is assumed. All the set operations below are ordinary definable operations on bounded-rank parameters, and their output ranks are <λ.

**Lemma 2 (permanent gap).** Let f be admissible, and suppose there is a sequence `(δ_i,μ_i : i<ω)` of pairs of inaccessible cardinals below λ with δ_i increasing cofinal in λ, δ_i<μ_i, and

    H_(δ_i)(f) ∩ [δ_i,μ_i) = ∅           for every i.              (2)

Let

    f=f_0,f_1,...,f_t

be a finite sequence of admissible self-embeddings at λ such that `E(f_(r+1))∈M_(f_r)` for each r<t. By Fact 1 their graphs belong to these models as well. Then every cofinal sequence `d:ω→λ` in `M_(f_t)` has its entries outside `[δ_i,μ_i)` for all sufficiently large i. The threshold may depend on the finite sequence and on d, but is independent of the sequence index m<ω.

**Proof.** Fix the finite chain and d. Choose ordinary finite-seed presentations in V for each graph f_(r+1) in M_(f_r), and for d in M_(f_t). For example, write

    f_(r+1)=J_(f_r)(F_r)(a_r),      d=J_(f_t)(D)(a_d).

The domain of each of these ground functions is a set of finite subsets of some ν<λ; the corresponding image-seed a is a finite subset of λ. Because there are only finitely many presentations, for all sufficiently large i the ranks of all these seed sets/domains, as well as all critical points of the finitely many f_r, are below δ_i. Fix such an i, put δ=δ_i, μ=μ_i, and let H=H_δ(f). By (2), H omits the ordinal interval `[δ,μ)`. We will work with this single, fixed collection H throughout the finite chain.

We first show, for t≥1, that there is for each `1≤r≤t` a limit ordinal `θ_r` with `μ≤θ_r<λ` such that

    θ_r ∈ H   and   W_(θ_r)(f_r) ∈ H.                           (3)

We describe a useful way of truncating any graph presentation. If `h=J_g(F)(a)` is one of the graph presentations above, we can regard F as a function whose values are all functions on V_λ, modifying it on an irrelevant set if necessary: this follows by Łoś from the fact that h is a function on V_λ in M_g, and J_g fixes λ with `V_λ^(M_g)=V_λ`. Use the identity function on V_λ as a harmless default. For a limit ordinal β<λ, define

    F^β(x) = W_β(F(x)).

The values are bounded-rank membership graphs, uniformly, so F^β∈V_λ. If additionally β<δ and the original function domain has rank below the inaccessible δ, then F^β∈V_δ. By applying J_g to this definition, the ordinary equality in its target, which computes all V_γ correctly for γ<λ, is

    J_g(F^β)(a) = W_(g(β))(h).                                 (4)

This step only uses the finite-seed presentation, ordinary set-definition reflection under the **full** elementary ultrapower embedding, and the absoluteness of bounded rank graphs. It is not an assumption that h is itself an image under application.

**First stage of (3).** Choose a limit β<λ with f(β)≥μ; f is cofinal on λ. Put `θ_1=f(β)`. Then `θ_1∈rng(f)⊆H`. Truncate the presentation of f_1 in M_f at β by (4). Since `F_0^β∈V_λ`, its image `J_f(F_0^β)=f(F_0^β)` belongs to rng(f)⊆H. The seed a_0 belongs to V_δ⊆H. Thus evaluating the image function at a_0 gives `W_(θ_1)(f_1)∈H`. This proves (3).

**Induction step of (3).** Suppose `g=f_r`, for `1≤r<t`, with θ=θ_r and h=f_(r+1). First g's ordinal range omits `[δ,μ)`. Indeed, if any ordinal image g(α) is in the gap, let α_0 be the first ordinal with g(α_0)≥δ. Since `crit(g)<δ` and the critical sequence of g is cofinal in λ, some critical-sequence member below δ has image at least δ. Therefore α_0<δ. The value g(α_0) is in the gap, by monotonicity of g. But g(α_0)<μ≤θ, so it is the actual ordinal recovered from `W_θ(g)` and α_0 (take the section at α_0). Both parameters lie in H, by (3) and `α_0∈V_δ`. Hence this value is in H, contradicting (2).

In particular, the first ordinal α_0<δ mapped to at least δ is mapped to at least μ, since no image is in the gap. Choose a limit ordinal β with `α_0≤β<δ`, so `g(β)≥μ`; this is possible because δ is inaccessible. Use the presentation (h=J_g(F_r)(a_r)) and the bounded function `F_r^β∈V_δ` described in (4). Define

    γ=min(θ,g(β)).

This is a limit ordinal at least μ, and it belongs to H: from `W_θ(g)` and β one can compute the truncated ordinal `g(β)∩θ`, which is just γ. For each x∈V_θ the membership graph similarly recovers `g(x)∩V_θ`. In particular

    J_g(F_r^β)∩V_θ = g(F_r^β)∩V_θ

is definable in H from `W_θ(g)` and `F_r^β∈V_δ`. The left-hand truncated set is simply the rank-θ part of the graph of the relevant image function, using `F_r^β∈V_λ`. Its actual value at a_r is the graph `W_(g(β))(h)` by (4).

We can read off `W_γ(h)` from this truncated set using the parameter a_r∈V_δ: an ordered pair z=(x,y) with x,y∈V_γ belongs to `W_γ(h)` exactly when the graph-pair `(a_r,z)` belongs to the image function `J_g(F_r^β)`. This pair is of rank <θ, because `γ≤θ`, θ and γ are limit ordinals, and a_r has rank <δ<μ≤γ. Therefore its membership is still visible in the truncated set. The set `W_γ(h)` is uniquely defined over V_λ by these H parameters and so is itself in H. With θ_(r+1)=γ this proves the induction step. There is no need for any actual closure of H under arbitrarily long sequences; only finite-parameter definability is used.

We now prove the conclusion for d. If `t≥1`, apply (3) to `g=f_t`, θ=θ_t; the same range-avoidance argument gives a limit β<δ with g(β)≥μ. For each m<ω define the ground ordinal-valued function D_m from D by evaluating its values at m, using 0 as default when not a function or not an ordinal value. Then (d(m)=J_g(D_m)(a_d)), since J_g fixes m and d is an ordinal sequence. If `d(m)<μ`, truncate these values to below β, replacing values ≥β by 0, to obtain D'_m. Its graph has bounded rank below δ (its domain was one of the fixed bounded domains), and by elementarity the value of the image at the seed is unchanged, because the original value was already `<μ≤g(β)`. Thus

    D'_m ∈ V_δ,      J_g(D'_m)(a_d)=d(m).

As `d(m)<μ≤θ`, the relevant graph pair `(a_d,d(m))` is of rank <θ. The membership graph `W_θ(g)` and the H parameters `D'_m,a_d` uniquely recover this ordinal value by taking the bounded part of the image function and evaluating there. Hence `d(m)∈H`. It follows that `d(m)` cannot belong to `[δ,μ)`. If t=0 use the presentation of d directly in M_f: for `d(m)<μ` choose any β<λ with `f(β)≥μ`, truncate D_m in the same way, and evaluate the actual image `f(D'_m)∈rng(f)` at a_d∈V_δ. Now D'_m need only belong to V_λ (not necessarily V_δ), which it does. This again puts the value in H.

Since the choice of δ_i only depended on the finitely many domain and seed bounds and critical points fixed at the start, every m<ω is handled by the same threshold. The lemma follows. ∎

This is the central step: there is no use of transitivity of the global Mitchell relation, nor any claim that an ultrapower of V by a later extender is contained in an earlier ultrapower. Indeed such containment is not generally available. The propagated invariant is the *eventual omission of whole ordinal intervals by every internal cofinal sequence*, not merely distinctness of the embeddings or disjointness of their direct ranges.

## 3. Two alternating blocked cones

We use exactly the pair supplied by Brooke-Taylor–Cramer–Miller Edwards. For any admissible j:V_λ→V_λ with critical sequence `(κ_n:n<ω)`, let `j^(0)=j` and `j^(n+1)=j · j^(n)` be its right powers under the usual rank-embedding application

    f · g = ⋃_(α<λ) f(g restricted to V_α).

Their critical points are κ_n, and the right powers are Σ¹₁ elementary. Form the two inverse limits

    k = j^(0) ◦ j^(1) ◦ j^(2) ◦ ... ,
    l = j^(1) ◦ j^(2) ◦ j^(3) ◦ ... .                           (5)

The notation denotes the stabilized finite composite evaluated on each x∈V_λ: since the later critical points increase to λ, they fix x for all sufficiently late stages. The maps are unique set functions determined by j. By their Proposition 14 (Laver's inverse-limit theorem), both are admissible. By their Proposition 19, and its application to the shifted list as in the proof of their Theorem 23 (pp. 17–18 and 22 in the preprint),

    Def^{V_λ}(rng(k) ∪ V_(κ_(2n)))   ∩ [κ_(2n),κ_(2n+1)) = ∅,
    Def^{V_λ}(rng(l) ∪ V_(κ_(2n+1))) ∩ [κ_(2n+1),κ_(2n+2)) = ∅.   (6)

All the κ_n are inaccessible V-cardinals. The two families of intervals partition the entire tail `[κ_0,λ)`. This is stronger than disjointness of ordinary ranges of k and l, and it is important to use their **definability gaps** (6). We acknowledge their square-root and inverse-limit arguments in full; (6) is the cited input, not our new result.

Consequently, if we take any admissible a reachable by a finite chain of graph-membership descents beginning at k, and any admissible b reachable by such a chain beginning at l, then

    M_a ∩ M_b has no element which is a cofinal ω-sequence in λ.       (7)

In fact, if d were such a shared sequence, Lemma 2 on the k chain would imply that its entries avoid every sufficiently late even interval, and Lemma 2 on the l chain would imply that its entries avoid every sufficiently late odd interval. Together these prohibit its entries from a whole tail of λ, contrary to cofinality. A chain of length zero is allowed on either side.

In particular, there cannot be a Mitchell edge between E(a) and E(b) in either direction. If e.g. `E(a)∈M_b`, Fact 1 gives `c(a)∈M_b`, whereas `c(a)∈M_a` by the elementary tail observation in §1. This contradicts (7). It also follows that E(a) and E(b) are distinct: otherwise their ultrapower models coincide, again sharing their own cofinal critical sequence.

## 4. Constructing the binary tree

Start with a rank-to-rank extender at λ, and let f_∅ be the restriction of its full ultrapower embedding to V_λ. Replace the initial extender by its canonical length-λ form if necessary. Having defined an admissible f_s, take its self-application

    j_s = f_s · f_s.

It is admissible by Laver's closure of Σ¹₁ maps under application. Its graph belongs to `M_(f_s)`: in fact it equals `J_(f_s)(f_s)`, where f_s on the right is the entire set graph, since the latter image is the union of the images of the bounded-rank restrictions of f_s, and `J_(f_s)(λ)=λ`. Equivalently `J_(f_s)(f_s) restricted to V_(f_s(α))` is the image by f_s of `f_s restricted to V_α` for every α<λ, and the image ranks are cofinal in λ.

Apply the construction (5) to j_s, defining `f_(s⌢0)=k` and `f_(s⌢1)=l`. These are admissible by Proposition 14. They are in `M_(f_s)` because the two constructions in (5) are canonical countable set-recursions from the set graph j_s and V_λ; that model is a transitive model of ZFC containing j_s and all of V_λ and therefore carries out these identical recursions, including the stabilized pointwise limits. We do not assume that this inner model agrees on all Σ¹₁ assertions about V_λ; its actual output graphs are the externally verified admissible maps. Thus their associated canonical extenders E(f_(s⌢i)) also belong to `M_(f_s)` by the construction in §1.

Moreover, every *strict ancestor's* ultrapower contains the graph and extender of every node below it. Induct on the finite depth: if `M_(f_u)` contains f_s and u is a proper initial segment of s, then it can form the set graph `j_s=f_s·f_s` from f_s by the same V_λ computation. It consequently contains both graphs of (5), and both canonical extenders derived from them. This induction requires no transitivity of the Mitchell relation itself. It establishes the positive direction of (1): whenever s is a proper initial segment of t, `E(f_t)∈M_(f_s)`.

Set `E_s=E(f_s)`. For s,t incomparable by extension, let u be their longest common initial segment and, without loss of generality, assume s follows child `u⌢0` while t follows child `u⌢1`. Take the finite chains of graph-membership descents from those children to s and t. The seeds and domains of the chains are finite in number, as required in Lemma 2. The two children were constructed from the **same** j_u by (5), so their interval families (6) alternate on the entire tail of λ. Applying (7) to the two chains rules out both possible Mitchell cross-edges and proves distinctness of the corresponding extenders. On comparable but different nodes, the positive edge and the absence of two-cycles for length-λ extenders (§1) rule out the reverse edge; irreflexivity rules out a self-edge. This proves (1), including distinctness on comparable nodes, and completes the theorem. ∎

## 5. A partial consequence for countable trees

If T is any countable rooted tree all of whose nodes have finitely many strict predecessors, it embeds into `2^{<ω}` preserving and reflecting extension. Map its root to the empty string. For each node, assign its children distinct natural-number labels n and append the corresponding prefix-free binary code `1^n0` to that node's string. Finite depth makes this recursion defined for every node, even with countably many children. The prefix-free property shows that two incomparable nodes are mapped to incomparable strings and that extension is reflected. For a countable forest, first adjoin a dummy common root and then restrict to the original forest. Theorem (1) therefore also realizes the decreasing orientation of every such countable tree as an induced Mitchell relation, still from one rank-to-rank extender. This is a partial contribution to Q5.2, not a solution for arbitrary countable trees with nodes at transfinite height and not an independent answer to be counted.

## 6. Exact scope and prior-work notes

* The only large-cardinal assumption is the original existence of a rank-to-rank extender (I2), not I1, I0, universal comparison, or additional forcing. All selected extenders are over the same original V and share the same λ.
* There are infinitely many freely branching **decreasing** Mitchell chains, as precisely expressed by (1). We do not assert that the opposite orientation, with common minimal rather than maximal ancestor, is isomorphic to this restriction. The source's surrounding question is about possible ill-founded Mitchell partial orders; the precise descending orientation is fully stated. We do not claim the arbitrary countable-tree Q5.2.
* The use of Brooke-Taylor–Cramer–Miller Edwards Proposition 19 is intentional and credited. Their disjointness theorem concerns iterated application images. A finite-seed ultrapower has many other elements, so mere application disjointness is not a substitute for actual Mitchell-order exclusion. Lemma 2 is the additional propagation argument that bridges this gap.
* The no-extra-edge result is about the complete induced relation, not an embedding only of the required forward inequalities.

**References and bounded prior audit.** In addition to the sources already linked:

- Richard Laver, *Implications between strong large cardinal axioms*, Ann. Pure Appl. Logic 90 (1997), 79–90, Theorems 1.3, 2.4 and 3.3. Standard I2 and Σ¹₁ correspondence and preservation under inverse limits; these are also explicitly invoked in the 2025 source's Theorems 10–11 and Proposition 14. For the precise I2 target convention (V_λ subset of target), see Alessandro Andretta and Vincenzo Dimonte, [*The iterability hierarchy above I3*, arXiv:1712.03877, Theorem 2.4](https://arxiv.org/abs/1712.03877), rather than the apparent extra `+1` in one printed equivalent in the 2025 source.
- Gabriel Goldberg, *Rank-to-rank embeddings and Steel's conjecture* (JSL), [author PDF](https://math.berkeley.edu/~goldberg/Papers/RankIntoRankEmbeddingsAndSteel%27sConjecture.pdf), especially Theorems 5.7–5.8, Lemmas 6.4 and 6.6, Theorem 6.7.

Exact and related web searches for Ben-Neria–Müller Q5.1, binary Mitchell trees of rank-to-rank extenders, and the 2025 authors' iteration-gap theorem in conjunction with Mitchell order found the original source and the above independent ingredients but no exact matching induced binary Mitchell tree proof. The current repository main tree contained no corresponding rank-to-rank/binary-MITCHELL problem; the similarly named generalized perfect-set Mitchell-order folder is a different problem. Both the original authors' public research lists and targeted 2025–2026 follow-up searches were checked; the source is currently arXiv v3 and the 2025 construction remains arXiv v1. The searches found no matching answer. The direct Hexagon API returned HTTP 200 and zero total works for all nine queries: `10.1007/s00153-021-00762-x`, `1908.10224`, `2508.02244`, `Infinite decreasing chains in the Mitchell order`, `binary Mitchell tree`, `Mitchell order binary tree`, `rank-to-rank extenders binary tree`, `rank-to-rank Mitchell branching`, and `iterated ranges Mitchell order`. This is an independently internally audited candidate new structural theorem (the ill-founded reverse-prefix interpretation of Q5.1), not an unqualified resolution of the usual opposite prefix orientation, a claim of global priority, or formal verification.
