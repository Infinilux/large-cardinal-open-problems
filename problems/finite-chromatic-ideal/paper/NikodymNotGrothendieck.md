# The finite-chromatic graph ideal is Nikodym but not Grothendieck

**Source.** M. Hrušák, M. A. Rincón-Villamizar, L. Sáenz, and C. Uzcátegui Aylwin, [*Grothendieck ideals of ℓ∞*, arXiv:2607.25095v2](https://arxiv.org/pdf/2607.25095v2#page=17), end of §3, p.17 (17 December 2026), explicitly leave both properties unresolved after correcting the earlier claim concerning the Nikodym property. Let E=[ω]^2 and G_fc consist of edge sets whose graphs on ω have finite chromatic number. This is a proper ideal on the countable set E, and we prove both answers in ZFC. The two properties refer to Definition 1.3 and the Banach space c_{0,I} of the paper, not arbitrary usages of those terms. Independent checks within the research project; no external review claimed.

## 1. The Nikodym property

For A⊆ω let cut(A) consist of the edges with one endpoint in A and the other outside A. Every cut belongs to G_fc. Conversely every finite-chromatic edge set is contained in a finite union of cuts, by taking the cuts of the classes of any finite proper coloring.

Suppose G_fc is not Nikodym. Apply Theorem 3.1 of the source to find bounded nonnegative finitely additive measures μ_n on P(E), with μ_n(I_n)=μ_n(E)≥n for I_n∈G_fc, and μ_n(I)→0 for every I∈G_fc. In particular μ_n(cut(A))→0 for every A⊆ω.

For real f,g∈ℓ∞(ω) define the continuous bilinear form

    T_n(f,g)= ∫_{ {i,j}∈E } (f(i)−f(j))(g(i)−g(j)) dμ_n.

The integrand is independent of ordering the endpoints. Integration against a bounded finitely additive measure is defined by uniform approximation by simple functions. For A,B⊆ω,

    |T_n(1_A,1_B)|≤μ_n(cut(A))→0.

Fix A. The maps B↦T_n(1_A,1_B) are bounded finitely additive signed measures on the entire power set P(ω), pointwise bounded in n. The classical Nikodym boundedness theorem gives uniform variation bounds for fixed A. Thus for each g, T_n(1_A,g) is bounded in n, separately for every A. Apply the same theorem again to the measures A↦T_n(1_A,g) for each fixed g. It follows that sup_n ||T_n(·,g)|| is finite for every g. The uniform boundedness principle applied to the operators g↦T_n(·,g) into (ℓ∞)^* now gives sup_n||T_n||<∞.

But for each n take a proper coloring of I_n with finitely many colors. Among the finitely many subsets of the color set, averaged uniformly, any edge of I_n crosses the associated cut with probability exactly one half. Finite additivity and the concentration on I_n give some subset A⊆ω with

    T_n(1_A,1_A)=μ_n(cut(A))≥ μ_n(E)/2≥n/2.

This contradicts the norm bound. Hence G_fc is Nikodym.

## 2. Coherent positive measures witnessing failure of the Grothendieck property

Write K=2^ω with fair-coin probability λ and let M be its complete Boolean measure algebra. Choose a dense injective map e:ω→K. For any finite binary string s, let C_s=e^{-1}([s]). The clopen cylinder algebra of K maps injectively to P(ω), since e is dense. Its inverse followed by the clopen-to-measure-algebra map is a Boolean homomorphism into M. By Sikorski's Boolean homomorphism extension theorem (complete Boolean algebra as codomain), it extends to a Boolean homomorphism π:P(ω)→M. This is not asserted to be countably additive; it preserves each finite Boolean operation and all cylinder classes.

For each n≥0 put

    D_n={(x,y)∈K×K : x|n=y|n and x(n)≠y(n)},
    E_n={(i,j)∈ω² : (e(i),e(j))∈D_n}.

Let λ_n be (λ×λ) conditioned on the clopen set D_n; the conditioning probability is 2^{−n−1}. Both marginals are λ, since for every fixed endpoint the set of possible other endpoints has the same λ-measure. Define on rectangles restricted to E_n the proposed measure by

    m_n((A×B)∩E_n) = λ_n(π(A)×π(B)),

using any measurable representatives of the measure algebra classes. This is well defined in representatives by the marginals.

To see that it extends to the algebra of finite unions of restricted rectangles, first observe that when (A×B)∩E_n is empty, for each pair s0,s1 of sibling strings of length n+1 (and either order), at least one of A∩C_{s0}, B∩C_{s1} is empty. Otherwise there would be a pair in E_n. Applying π preserves the emptiness, since π(C_u)=[u] in M. Hence the corresponding measurable rectangle has conditional measure zero. Given any two finite rectangular presentations, refine the A's and B's into finite Boolean partitions of ω; every rectangular cell empty after restriction to E_n has zero conditional measure. All nonempty cells give a common finite disjoint partition; finite Boolean operations on the rectangles and complement agree, modulo the measure algebra of λ_n. Thus m_n is a well-defined nonnegative finitely additive probability on this algebra.

The integration operator on its simple functions has norm 1 and takes the constant 1 to 1. A real Hahn–Banach extension to all ℓ∞(E_n) with norm 1 retains that value and is positive: for 0≤f≤1, F(f)=1−F(1−f)≥0, and rescaling handles every bounded positive function. Therefore it supplies a nonnegative finitely additive probability on P(E_n).

Forget the edge ordering via (i,j)↦{i,j}, and view the resulting measure ν_n on P(E) as supported on the graph

    I_n={{i,j}: e(i),e(j) first differ at bit n}.

The I_n are disjoint and bipartite by splitting the nth bit, so I_n∈G_fc and ν_n(I_n)=1. For a fixed A⊆ω and ε>0, choose a clopen set U depending only on the first k bits with λ(π(A)△U)<ε (choose any measurable representative for π(A)). For n≥k, U(x)=U(y) on D_n. Consequently, using the two marginals λ,

    ν_n(cut(A))
     = λ_n(1_{π(A)}(x)≠1_{π(A)}(y))
     ≤ 2λ(π(A)△U)<2ε.

The equality uses only the two rectangles A×(ω\A), (ω\A)×A, so every Hahn–Banach extension has this value. Since ε is arbitrary, ν_n(cut(A))→0. Every member of G_fc is contained in a finite union of such cuts, so ν_n(I)→0 for all I∈G_fc.

These pairwise disjoint supported positive probability measures and sets I_n satisfy the source Theorem 2.2(4), with a_n=1 (or (2) with a strict bound ε=1/2). Therefore c_{0,G_fc} is not Grothendieck. This completes the two explicit questions.

## Scope and source audit

The proofs use classical Nikodym boundedness, Banach–Steinhaus, Sikorski extension and Hahn–Banach. The new proposed result is the designation and separation for this specific graph ideal, not the first abstract separation of these properties; cf. the related Boolean-algebra results of [Sobota–Żuchowski, arXiv:2510.19744](https://arxiv.org/abs/2510.19744). The paper's §4 isomorphism-class cardinality questions remain separate. Exact title, identifier, property names, and finite-chromatic graph terminology were searched, including WRS paper/answer JSON and public research indexes; no directly matching prior answer was located on 2026-12-28. The authors' v2 is the checked source; version 1's withdrawn incorrect claim is not treated as prior proof. This is a bounded priority check.
