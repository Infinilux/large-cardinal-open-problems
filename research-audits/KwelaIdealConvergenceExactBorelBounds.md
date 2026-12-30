# Sharp Borel bounds for ideal convergence and ideal-characterized subgroups
**Status:** Complete paper proof, pending independent review.

**Result and scope.** Kwela's [*On Farah ideals and beyond*, arXiv:2611.03432v1, §1](https://arxiv.org/html/2611.03432v1#S1), asks whether every Fσδ ideal, without the Farah condition, yields an Fσδ characterized subgroup. The answer is yes. More generally, for any countable Borel level α≥1, the bounds for Π⁰_α and Σ⁰_α ideals are Π⁰_α and Π⁰_{α+1}, respectively. This improves both bounds in Filipów–Kwela–Leonetti–Tryba [arXiv:2607.12192v2, Theorem 2.5(ii)–(iii)](https://arxiv.org/html/2607.12192v2#S2.SS3) by one level. The bounds are optimal, already for characters of the circle, whenever there is a complete ideal of the corresponding input class. The proof only uses continuous threshold functions and heredity for the upper bounds. It concerns a sequence's *ideal convergence*, not the separate problem concerning existence of an ideal-positive convergent subsequence (ideal limit points).

## 1. Removing discontinuities in a separate threshold parameter

Let X be a metrizable space, let g_n:X→[0,∞) be continuous for n∈ω, and let I⊆2^ω be downward hereditary (it may, in particular, be an ideal). Identify subsets of ω with their characteristic functions. Fix T=(0,1) and consider

    L={x : ∀ε>0, {n:g_n(x)≥ε}∈I}.

Define C={(x,t)∈X×T : g_n(x)≠t for every n}. This is Gδ, and every section C_x is co-countable, hence comeager. The map A:C→2^ω given by A(x,t)={n:g_n(x)>t} is continuous: for each n the only two possibilities on C are the relatively open conditions g_n(x)>t and g_n(x)<t.

If I belongs to a Borel pointclass Γ (Σ⁰_α or Π⁰_α), the set A⁻¹(I) belongs to Γ in the subspace C, so there is S∈Γ(X×T) with A⁻¹(I)=C∩S. Existence of a same-class extension follows inductively from the relative topology, complements in the subspace, and countable unions. No assertion that S behaves correctly on the exceptional pairs is needed.

For every x the following three conditions are equivalent:

1. x∈L;
2. S_x is comeager in T;
3. For every k≥1, S_x∩(0,2⁻ᵏ) is nonmeager in (0,2⁻ᵏ).

For (1), heredity makes all strict-threshold sets acceptable, so C_x⊆S_x. Conversely, if (1) fails at ε>0, then for each 0<t<min(1,ε), the strict threshold set contains {n:g_n(x)≥ε}, hence does not belong to I by heredity. As S agrees with A⁻¹(I) on C, S_x is then contained in the countable set T∖C_x throughout the initial interval. This contradicts (2) and contradicts (3) for k sufficiently large. This is also the reason strict > in the continuous threshold map handles the ≥ convention of the source.

## 2. The two category quantifiers

For a nonempty open U⊆T and a Borel R⊆X×T, write R^{*U} for the set of x with R_x comeager in U, and R^{△U} for the set with R_x nonmeager in U. Then the * operation preserves Π⁰_α and the △ operation preserves Σ⁰_α. Here is a short proof, including the rank bookkeeping. For open R, R^{△U} is just the projection of the open set R∩(X×U), hence open. The assertion for closed R under * follows by complementation. At each ordinal stage α>1, suppose R∈Σ⁰_α and write R=⋃_i R_i with R_i∈Π⁰_{β_i}, β_i<α. A countable union is nonmeager in U iff one summand is. Moreover, since each R_{i,x} is Borel and has the Baire property, it is nonmeager in U iff it is comeager in some nonempty basic open V⊆U. Thus

    R^{△U}=⋃_i ⋃_{V⊆U nonempty basic} R_i^{*V},

which is Σ⁰_α by the induction hypothesis and the countable base. Complementation gives the Π⁰_α assertion at the same stage. This argument works at limit stages as well.

Apply this to (2) when I is Π⁰_α, and to (3) when I is Σ⁰_α. In the former case L∈Π⁰_α, and in the latter L is a countable intersection of Σ⁰_α sets, hence Π⁰_{α+1}. For the specific Fσδ claim one does not even require metrizability of X: write S=⋂_i⋃_j F_{ij} with each F_{ij} closed. For each i and each nonempty rational basic interval U, the condition that some j and some nonempty basic V⊆U have {x}×V⊆ F_{ij} is Fσ in x (the condition on each fixed j,V is an intersection of closed slices). Their intersection is exactly (2), hence Fσδ over any topological X.

For a topological abelian group and continuous characters v_n:X→R/Z use g_n(x)=||v_n(x)||, the distance to 0 on the circle. Then L is H_v(I) exactly. Likewise, taking g_n((x_i)_{i∈ω},y)=d(x_n,y) gives the same Borel bounds for the convergence relation in M^ω×M for any Polish metric space M.

## 3. Optimality, already on the circle

Here ideals contain the finite sets. First note the following explicit continuous encoding for the fixed integer sequence a_n=2^{m_n}, where m_0=0 and m_{n+1}−m_n=n+2. Let t_n(b) be any sequence of continuous functions of an input b∈2^ω, each with a finite image contained in real representatives [0,1) of the circle. Let ℓ_n=m_{n+1}−m_n and concatenate the ℓ_n-bit binary representation of floor(2^{ℓ_n}t_n(b)) as the successive blocks of the binary expansion of x(b), read modulo 1. The individual blocks are continuous because each t_n has finite image, and the concatenated binary expansion defines a continuous map to the circle. The first ℓ_n bits after m_n provide a truncation of t_n to error at most 2^{−ℓ_n}; the remaining binary tail has the same bound. More explicitly, the truncated prefix and t_n and the shifted binary value all lie in the same closed dyadic interval of length 2^{−ℓ_n}, allowing endpoints. Therefore

    ||a_n x(b)−t_n(b)|| ≤ 2^{−ℓ_n} → 0.

It follows that a_n x(b) tends to 0 along any ideal containing Fin iff t_n(b) does. Indeed, at each ε>0, the bad-index set for either sequence is contained in the bad-index set for the other at ε/2 together with a finite error set. Related pointwise asymptotic interpolation for arbitrary sequences with a_{n+1}/a_n→∞ is already given in Filipów–Kwela–Leonetti–Tryba, Proposition 3.1; the binary-block version here makes the reduction continuous for the finite-valued tests we need.

* If I is Π⁰_α-complete, set t_n(b)=b(n)/2. The bad-index set at any 0<ε≤1/2 is exactly {n:b(n)=1}. This continuously reduces I to H_a(I) in the circle, achieving Π⁰_α-completeness.
* If J is a Σ⁰_α-complete ideal, identify indices with ω×ω via a fixed bijection and let I consist of A whose nonempty rows form a finite set, with each row A_i∈J. This is a Σ⁰_α ideal for α≥2: take a countable union over the allowed initial bound for nonempty rows, intersecting the finitely many Σ⁰_α row tests with the closed all-later-rows-empty test. Single-row embedding of J makes I Σ⁰_α-complete. For b∈2^{ω×ω}, put t_{(i,j)}(b)=2^{−i−1}b(i,j). Every positive threshold sees only finitely many rows, and every row is seen by some threshold. Thus membership in H_a(I) is exactly the condition ∀i, {j:b(i,j)=1}∈J. The latter is Π⁰_{α+1}-complete because any Π⁰_{α+1} subset of a zero-dimensional Polish test space is a countable intersection of Σ⁰_α sets, and independent continuous reductions for these tests assemble into the row matrix b. This establishes sharpness whenever there is a Σ⁰_α-complete ideal, not an assertion that every α has such an ideal.

For α=2, J=Fin is Σ⁰₂-complete. For completeness, an Fσ test ⋃_j F_j on Baire space with closed F_j reduces to Fin by writing at bit n whether the least j≤n with F_j∩[x↾n]≠∅ (or n+1 if none) has increased since the preceding stage. This least index is nondecreasing and stabilizes exactly for x∈⋃_j F_j, and each bit depends only on x↾n. At this level one can also use I=Fin itself rather than the finite-row presentation: a threshold sees finitely many rows, so the union of their bad indices is finite iff each of them is finite.

## Source check

The latest public Kwela preprint (v1, 2 November 2026) explicitly isolates the non-Farah Fσδ subgroup question in its introduction. The earlier Theorem 2.5 of Filipów–Kwela–Leonetti–Tryba proves the Farah bound and the weaker general Π⁰_{α+1}/Π⁰_{α+2} bounds. Zhong–Tang–Zhao [arXiv:2612.37061v1](https://arxiv.org/html/2612.37061v1) treats the statistical/analytic-P-ideal setting; in particular its compact-metrizable result concerns Polishability for analytic P-ideals. That is distinct from removing the Farah assumption for all Fσδ ideals and the general hierarchy improvement here. Targeted searches did not locate a prior statement of these exact bounds. The relative category-quantifier facts themselves are standard; the above proof is included to isolate their application to variable thresholds.
