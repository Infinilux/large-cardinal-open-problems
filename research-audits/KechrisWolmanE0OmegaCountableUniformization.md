# Measure and category countable invariant uniformization fail for E₀^ω
**Status:** Complete paper proof, pending independent review.

**Scope.** This establishes the failures of (b) and (c) of Kechris–Wolman Conjecture 1.15 for E₀^ω, and therefore for every Borel equivalence relation above E₀^ω under Borel reducibility. It does not address their Kσ property (d) for E₀^ω, or the conjecture for arbitrary relations. The very same two test relations proposed for E₁ in their Problem 5.3 already work for E₀^ω. The proof for E₀^ω needs a separate localization argument because one cannot replace a whole row within a single E₀^ω-class.

**Source.** Alexander S. Kechris and Michael Wolman, [*Invariant uniformization*, arXiv:2405.15111v3, §5, pp. 46–49](https://arxiv.org/pdf/2405.15111v3#page=46), especially Problem 5.3 and the paragraph preceding Proposition 5.7, which identifies E₀^ω as open for these properties. Compare the [author PDF](https://michael.wolman.ca/papers/invariant_uniformization.pdf#page=46). The authors already prove the transfer under Borel reducibility (Lemma 5.1). This manuscript proves the Borel, sequence-valued statement used in the source. It does not use an analytic-graph strengthening of the E₁ argument.

## 1. Test relations

Write Y = 2^ω, with bitwise addition modulo 2, its compact topology and Haar probability μ. Let X = Y^ω, with Haar product probability λ. Let H be the group of finite-support elements of Y, now equipped with the discrete topology, and let G = H^ω with its Polish product topology. Its action on X is translation, continuously, and its orbit relation is E₀^ω: two points are equivalent if each pair of corresponding rows differs on finitely many bits. The entire group G can change bits in infinitely many different rows.

Fix a dense Gδ, μ-null subset B of Y. Define

    Q(r,y)   iff   r+h+y∈B for every h∈H.

This is Borel, indeed Gδ. Its horizontal and vertical sections are all comeager and null: each is a countable intersection of translates of B. In addition Q(r+h,y) is equivalent to Q(r,y) for any h∈H. Set

    P_x  = {y : ∃m ∀n≥m ¬Q(x_n,y)},
    P′_x = {y : ∀m ∃n≥m Q(x_n,y)}.

Thus P and P′ are Borel, E₀^ω-invariant and complementary, with P_x μ-conull and P′_x comeager for every x. Suppose that f:X→Y^ω is Borel and its range sets S_x are E₀^ω-invariant. We will show f cannot be a uniformization of either relation. Write a(x)=f(x)_0 and b_k(x)=f(x)_k. For every γ∈G, every x∈X, some k has a(x+γ)=b_k(x).

## 2. Category localization

For a nonempty basic clopen cylinder q in X and k∈ω put

    C(q,k) = {γ : a(x+γ)=b_k(x) for comeager many x∈q}.

These sets are Borel by Borel category quantification (the comeager-section Vaught transform). They cover G: for fixed γ the countably many equality sets cover X, so one is nonmeager, and by the Baire property it is comeager in some nonempty basic cylinder. Hence some C(q,k) is comeager in a nonempty basic open block O of G. Shrink O within itself to prescribe the values of γ in every row mentioned by q; this retains the comeagerness. We may write O as a coset of the subgroup G_J of elements zero in some finite set of full rows J, with J containing the rows of q. For all γ∈O the translated cylinder r=q+γ is the same. In product notation r=U×Y^{ω∖J}, with U a nonempty clopen subset of Y^J.

Fix any τ∈G_J. Since O+τ=O, both C(q,k)∩O and its translate by τ are comeager in O and have nonempty intersection. Choose γ with γ,γ+τ∈C(q,k)∩O. Then for comeager many x∈q both a(x+γ) and a(x+γ+τ) equal b_k(x). Translating to r gives

    a(z)=a(z+τ) for comeager many z∈r.                  (1)

Apply (1) only to the countable subgroup of tail flips with finite support in the set of all bits of the rows outside J. By Kuratowski–Ulam, for comeager many u∈U, all these a(u,·) equalities hold on comeager sets in the tail space. On each such u, each bit of this Borel function has one value on a comeager set: otherwise two opposite bit values would each hold on comeager subsets of some basic cylinders, and a finite flip takes one cylinder to a cylinder meeting the other. On their nonempty open intersection the two different bit values, together with (1) for that flip, would hold simultaneously on a comeager set, a contradiction. Thus a(u,·) is generically constant. Define F(u) bit by bit, giving bit 1 exactly when the corresponding 1-set is comeager in the tail. Again Borel category quantification makes F Borel, defining it even on the exceptional parameters. By countable intersection and Kuratowski–Ulam, a(x)=F(x↾J) for comeager many x∈r.

For every n∉J, equation Q(x_n,F(x↾J)) holds for comeager many x∈r: fix all rows other than n and use the comeagerness of the horizontal sections of Q, followed by Kuratowski–Ulam. Intersecting over n∉J together with the agreement set, we obtain a comeager set in the nonempty r on which a(x)∈P′_x. Therefore there is no uniformization of P. Indeed, the same proof works in any preassigned nonempty starting cylinder p by restricting γ to the open subgroup zero in the rows of p and q⊆p, and then r⊆p; consequently the obstruction occurs on a comeager set of X.

## 3. Measure localization

Write λ_q for Haar probability conditioned on a nonempty basic clopen cylinder q. Fix ε=1/8. This time put

    C(q,k) = {γ : λ_q({x : a(x+γ)=b_k(x)}) > 1−ε}.

The sets are Borel by parameterized integration of a bounded Borel function. They cover G: for fixed γ one of the countably many equality events has positive probability, and it has relative density >1−ε in some basic cylinder by density of the increasing finite-coordinate algebras (the martingale density theorem). Choose q,k,O,J,r and U as in the category argument. For each τ∈G_J choose γ and γ+τ simultaneously in C(q,k)∩O. On q the probability that either corresponding equality to b_k fails is at most 2ε. Translation preserves Haar measure and sends q to r, independently of which γ in O is chosen. Hence

    λ_r({z:a(z)≠a(z+τ)}) ≤ 2ε     for every τ∈G_J.      (2)

Under λ_r, conditional on the full rows u∈U, the remaining rows are still independent Haar rows. Let ν_u be the distribution of a(u,t) for the random tail t. For every output-prefix length L, we claim that with independent Haar tails t,t′ we have

    Pr(a(u,t)↾L ≠ a(u,t′)↾L) ≤ 2ε,                    (3)

where u is distributed according to conditional Haar probability on U. To see this, enumerate the tail bit positions. In (2), take τ uniformly among the finite group of translations supported on the first N tail bits, and compare only the first L output bits. Approximate the finite-valued Borel map a↾L, in probability under λ_r, by finite-coordinate functions. For a given approximant g and any N containing all tail bits on which g depends, the values g(u,t) and g(u,t+τ) have the same joint distribution as g(u,t) and g(u,t′), because the first N tail bits of t+τ are independent from those of t and uniformly random. The disagreement probability with each original map differs by at most twice the approximation error, since both (u,t) and (u,t+τ) have marginal λ_r, and likewise for (u,t′). Errors can be made arbitrarily small. This proves (3).

By letting L increase in (3), independent tails have equal full outputs with probability at least 1−2ε, or equivalently

    ∫_U ∑_{y:ν_u({y})>0} ν_u({y})² du ≥ 3/4.           (4)

Here for each u the diagonal probability equals the squared atom sum by Fubini; it is measurable, also as a decreasing limit of finite prefix matching probabilities. If no atom of ν_u has mass >1/2, its squared atom sum is at most 1/2. Thus on a positive-measure set of u a unique atom has mass >1/2. The atom can be recovered Borelly: the relation ν_u({y})>1/2 is Borel, since ν_u({y})=lim_L ν_u([y↾L]) and prefix probabilities are Borel by integration. By Lusin–Novikov this relation with at most one point in each section is the graph of a Borel partial function. Extend it by a constant to a total F:U→Y. Consequently a(x)=F(x↾J) on a set of positive λ_r-probability.

For every n∉J, Q(x_n,F(x↾J)) holds only on a λ_r-null set, by Fubini and the null horizontal sections of Q. On the positive-probability agreement set, after a null set is removed for all n∉J, a(x) therefore belongs to P_x. This is incompatible with a uniformization into P′.

## 4. Scope and related work

Since the complete measure and category failures hold for E₀^ω, Lemma 5.1 of Kechris–Wolman gives the same two failures for every relation above E₀^ω under Borel reducibility. This proof does not reduce E₀^ω to a Kσ-class relation, and it does not prove the Kσ clause for E₀^ω. The elementary localization results are compatible with nontrivial E₀^ω-invariant maps to countable sets, such as an enumeration of the E₀-class of the first row.

The same finite-row phenomenon also follows from Assaf Shani, [*Countable products of countable equivalence relations*](https://people.math.harvard.edu/~shani/Papers/countable-products.pdf#page=9), Lemma 2.4 and Proposition 3.5, in both the random and Cohen settings. Applied to the homomorphism that enumerates the invariant countable range set, these results place its members in finite-row generic extensions, where they are Borel readings of finitely many rows. The localization arguments above are elementary proofs of the needed specialization. The application to the two Kechris–Wolman uniformization failures is distinct from this prior ingredient.

The finite-row localization is also related to the no-choice and intermediate-model analysis of E₀^ω (e.g. Kanovei, Sabok and Zapletal, *Canonical Ramsey Theory on Polish Spaces*, §4.3, using a different E₀-forcing setup). The arguments here use directly the topology of the product of discrete flip groups, and ordinary Baire category and Haar product measure on X, without presuming anything about finite supports in an invariant inner model. Targeted priority searches did not locate the same two uniformization failures; that is not a claim of exhaustive priority.
