# The two E₁ counterexamples in Kechris–Wolman Problem 5.3
**Status:** Complete paper proof, pending independent review.

**Scope.** Both answers to Problem 5.3 of Alexander S. Kechris and Michael Wolman, *Invariant uniformization*, are negative. In fact, neither specified relation has an E₁-invariant uniformization with an analytic graph and nonempty countable values. This yields the two missing measure/category failure clauses for E₁ in their Conjecture 1.15 (see §1.4 and §5), not the full conjecture for arbitrary equivalence relations.

**Source.** [arXiv:2405.15111v3, p. 47](https://arxiv.org/pdf/2405.15111v3#page=47) and [Wolman's matching author PDF, p. 47](https://michael.wolman.ca/papers/invariant_uniformization.pdf#page=47). This is Problem 5.3 in the typeset PDF, appearing as “3.” in the [HTML end of §5](https://arxiv.org/html/2405.15111v3#S5). The author website calls it a preprint. The 2025 Caltech thesis Problem 3.5.4 instead records the older eventual-inequality example, whose positive *countable* uniformization is explicitly noted in the current preprint immediately after Problem 5.3.

## The two specified relations

Let Y = 2^ω with its product topology and its Haar probability μ for coordinatewise addition modulo 2, and let X = Y^ω. On Y, r E₀ s means that r and s differ on finitely many bits. On X, x E₁ x′ means that x and x′ differ on finitely many whole Y-valued coordinates. Let B ⊆ Y be a dense Gδ set of μ-measure zero, as in the problem. Let H ⊆ Y be the countable subgroup of finite-support elements. The relation in the problem is

    (r,y) ∈ Q    iff    for every h ∈ H, r + h + y ∈ B.

It is Gδ, since each translated addition map is continuous. For every fixed y ∈ Y the section Q^y = {r : (r,y) ∈ Q} is both comeager and μ-null: it is the intersection of countably many translates of B, one of which is B+y. The same statement holds for every fixed r and Q_r = {y : (r,y) ∈ Q}.

Define the requested sets

    P_x  = {y : for all sufficiently large n, y ∉ Q_{x_n}},
    P′_x = {y : for infinitely many n, y ∈ Q_{x_n}}.

The sets P, P′ are Borel, complementary and E₁-invariant. For each x, P_x is conull because ⋃_n Q_{x_n} is null, and P′_x is comeager because it contains ⋂_n Q_{x_n}. In particular each section in either relation is nonempty.

## The row-replacement argument

**Proposition.** Let S ⊆ X×Y be analytic, with each S_x nonempty and countable. Suppose S_x = S_{x′} whenever x E₁ x′. Then:

1. For μ^ω-almost all x, every member of S_x misses every Q_{x_n}.
2. For a comeager set of x, every member of S_x belongs to every Q_{x_n}.

**Proof.** Fix n. Identify X with Y^{ω∖{n}}×Y, writing a point as (u,r) where r = x_n. For each u, E₁-invariance implies that S_(u,r) is independent of r: its value is the fixed countable set C_u = S_(u,0). Therefore the two exceptional sets

    A_n = {x : there exists y ∈ S_x with (x_n,y) ∈ Q},
    D_n = {x : there exists y ∈ S_x with (x_n,y) ∉ Q}

have sections in the r-coordinate, at u, equal to ⋃_{y∈C_u} Q^y and ⋃_{y∈C_u}(Y∖Q^y), respectively. The first is μ-null and the second is meager, by countability of C_u. Both A_n and D_n are analytic: they are projections of the intersection of S with the Borel condition displayed in their respective definitions. They thus have universal measurability and the Baire property. Fubini for the completed product probability gives μ^ω(A_n)=0 (equivalently, apply ordinary Fubini to a Borel modification modulo a subset of a Borel product-null set). Kuratowski–Ulam gives that D_n is meager. Take the union of the exceptional sets over n in each case. ∎

If S were a uniformization of P′, on the conull set from (1) we would have S_x⊆P_x, a contradiction to nonemptiness and complementarity. If S were a uniformization of P, on the comeager set from (2) we would have S_x⊆P′_x, again a contradiction. The required Borel sequence-valued uniformizations are special cases: if f:X→Y^ω is Borel and its range sets are invariant, then S = ⋃_k {(x,f(x)_k): x∈X} is Borel and meets the hypotheses. No invariance of the individual enumerating functions is used.

## Consequence for Borel reducibility

Together with the authors’ preceding Proposition 5.2, E₁ fails all three properties (measure, category and Kσ countable invariant uniformization) in Conjecture 1.15. The two new failures transfer to every Borel E with E₁ ≤_B E by their Lemma 5.1; their existing Kσ failure transfers as well. None of this classifies equivalence relations not known to be above E₁. In particular, it gives no conclusion concerning E₀^ω or turbulent actions in general.

For clarity, the row-replacement proof uses opposing measure/category behavior of the *horizontal* sections of Q. It does not assert that every Borel E₁-invariant map to countable subsets of Y is generically constant, nor rule out the authors’ older eventually-unequal relation with a uniformization: the horizontal sections of equality are singletons, not comeager.
