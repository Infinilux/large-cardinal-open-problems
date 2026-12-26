# A Carathéodory set without norm-preserving extension

**Candidate full answer to Kosiński–McCarthy, *Carathéodory sets in the tridisk*, Rev. Mat. Iberoam. 42 (2026), 393–404, [Problem 6.3, p.403](https://ems.press/content/serial-article-files/52362#page=11), preprint [arXiv:2505.05746](https://arxiv.org/abs/2505.05746).** We construct a Cartan pair in which the intrinsic Carathéodory distance is the restriction of the ambient one, but even a polynomial restricted to the variety has no norm-preserving holomorphic extension to the ambient domain. The ambient domain is not the tridisk; this is the general Cartan-pair question as worded in Problem 6.3.

Let v₁=e₁,v₂=e₂,v₃=e₃,v₄=−(1,1,1) in C³. Their only independent complex linear relation is Σv_i=0. Set
    B={Σ_i c_i v_i: Σ_i |c_i|≤1},    Ω=int B,
    V=Ω∩(⋃_{i=1}^4 C v_i).
The first three vectors span C³, so B is a compact balanced convex body with nonempty interior. Ω is bounded convex and hence pseudoconvex. V is an algebraic analytic subset of Ω (finite union of lines), giving a Cartan pair.

The crucial observation is that for any two distinct i,j and any a,b∈closed unit disk, there is a complex linear functional ℓ mapping Ω to the open unit disk and having ℓ(v_i)=a, ℓ(v_j)=b. Assign the other two values −a,−b, in either order. The sole linear relation is respected, so there is a unique such ℓ on C³. The triangle inequality gives |ℓ|≤1 on B; on Ω the inequality is strict (by the maximum modulus principle, including constant zero). In particular the intersection of Ω with each line is exactly {tv_i:|t|<1}, since it contains this disk by balanced convexity and the functional with ℓ(v_i)=1 excludes any larger radius.

## Equality of Carathéodory distances

Use the equivalent pseudohyperbolic-distance formulation, with ρ(u,v)=|u−v|/|1−conj(v)u|. The supremum over holomorphic disk-valued maps on V is an upper bound for the corresponding supremum over maps on Ω by restriction.

For two points tv_i,sv_i on a single branch, every holomorphic f:V→D obeys ρ(f(tv_i),f(sv_i))≤ρ(t,s) by Schwarz–Pick on the parameter disk, and the linear functional ℓ with ℓ(v_i)=1 attains equality.

For p=tv_i,q=sv_j on distinct branches, postcompose f with a disk automorphism taking f(0) to zero. Pseudohyperbolic distances are unchanged, and the one-variable Schwarz lemma gives |f(p)|≤|t|, |f(q)|≤|s|. The hyperbolic triangle inequality yields
    ρ(f(p),f(q)) ≤ (|t|+|s|)/(1+|t||s|).
The observation supplies a linear functional with ℓ(p)=|t|, ℓ(q)=−|s| by choosing the two appropriate unit phases (arbitrary phases for zero points). It attains the bound. Thus both suprema coincide for every pair, as required.

## Failure of norm-preserving extension

Write ω=e^{2πi/3} and take
    L(z)=z₁+ωz₂+ω²z₃,     P(z)=L(z)+z₁z₂.
On the first three branches P(tv_i)=ω^{i−1}t, and on the fourth branch P(tv₄)=t² since 1+ω+ω²=0. Hence ||P|_V||∞=1.

Suppose a norm-preserving holomorphic extension F to Ω existed. Since it is nonconstant, the maximum principle makes F disk-valued. By its restriction F(0)=0 and its derivative at zero is L (determined by the first three branches). Let u_i=ω^{−(i−1)}v_i, i=1,2,3. Every convex combination w=Σα_i u_i with α_i>0 and Σα_i=1 lies in B, and L(w)=1. Multiplication by any scalar of modulus less than one sends w into Ω. The holomorphic disk function ζ↦F(ζw) fixes zero and has derivative 1 there. Equality in the Schwarz lemma forces F(ζw)=ζ=L(ζw).

In particular F−L vanishes on the set {Σ_i t_i u_i:t_i>0,Σ t_i<1}, open in the maximally totally real plane spanned over R by the three complex-linearly independent u_i. Locally, expand F−L in its complex Taylor series in this basis at an interior point of the real set. Vanishing on a real open neighborhood forces all its Taylor coefficients zero, and the holomorphic identity theorem on the connected Ω gives F=L. But L(tv₄)=0 while P(tv₄)=t² for t≠0, a contradiction. This disproves norm-preserving extension.

## Provenance and novelty boundary

The authors' subsequent [arXiv:2612.29832](https://arxiv.org/abs/2612.29832) establishes extension results in the tridisk, addressing other questions in the same source. It does not address this convex domain and we do not claim novelty for those tridisk results. Their November 2026 paper arXiv:2611.28931 explicitly noted the lack of an example separating the two properties at that time. Existing results for strictly convex/strongly linearly convex domains do not apply to the present balanced convex body. Searches of actual WRS research and answer indexes, IIS, Hexagon, Transoperability, aiXiv (including the linked tridisk follow-up), and ordinary literature found no matching general example. The construction and calculation use standard one-variable complex analysis and holomorphic uniqueness, and are presented as a candidate proof subject to external review, not a guarantee of priority.
