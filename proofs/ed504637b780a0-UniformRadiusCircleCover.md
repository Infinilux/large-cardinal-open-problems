# Uniform-radius ball covering of the chordal Lipschitz circle

Candidate affirmative answer to Langemets–Mõttus–Saealle, [arXiv:2607.10409v1, Q5.5](https://arxiv.org/pdf/2607.10409v1#page=25). Real Banach spaces as in the source.

**Theorem.** With chordal distance d(z,w)=|z−w|, X=Lip₀(T) has SBCP: some R>0 and countably many norm-one g_j satisfy S_X⊂⋃B(Rg_j,R).

For L∈[π/2,π], put D_L=2sin(L/2), c₁=D_L/L, c₂=D_L/(2π−L). On angular coordinates modulo 2π let g_L(t)=D_L−c₁t for 0≤t≤L, and g_L(t)=c₂(t−L) for L≤t≤2π. Subtract its basepoint value after rotations/reflections.

For x,y with shorter arc separation ℓ, the absolute increment is at most min(c₁ℓ,D_L), since c₂≤c₁. Strict decrease of 2sin(ℓ/2)/ℓ on (0,π] makes the signed chord slope strictly below one when ℓ<L or ℓ>L. At ℓ=L, equality requires the unique maximum and minimum, x=1 and y=e^{iL}. Thus the norm is one with precisely one ordered signed norming pair.

**Uniform local slope gap.** Write x=e^{iu}, y=e^{i(L+v)}, s=|u|, t=|v|. If s,t≤ε<π/8, then D=d(x,y)=2sin((L+v−u)/2). With Δ=g_L(x)−g_L(y) and z₊=max(z,0),

Δ=D_L−c₁(u₊+(-v)₊)−c₂((-u)₊+v₊).

Taylor's theorem (second derivative bounded by 1/2) gives

D−Δ≥(c₁−cos(L/2))(u₊+(-v)₊)+(c₂+cos(L/2))((-u)₊+v₊)−(s+t)²/4.

The two coefficients have a positive common minimum m over the compact interval of L: for the first use sin z−z cos z>0 for z∈[π/4,π/2]. Choose ε≤m and ε<π/8. Then D−Δ≥η(s+t) with η=m/2 uniformly.

**Uniform remote gap.** The arc-Lipschitz constants c₁≤2√2/π<1. For ℓ sufficiently small the slope is consequently bounded above by q<1 uniformly in L. For ℓ bounded away from zero and max(d_arc(x,1),d_arc(y,e^{iL}))≥ε, the triples (L,x,y) form a compact set on which the signed ratio is continuous and strictly below one, by uniqueness. Thus Δ/D≤1−β for some uniform β>0 outside the local neighborhood. Rotation/reflection preserves the constants.

Choose R≥1/η and Rβ>1. Take every ordered pair (a,b) in a fixed countable dense subset of T at shorter arc distance L∈[π/2,π], and form the appropriately rotated/reflected profile g_ab. Given f∈S_X, one such pair has h=f(a)−f(b)>0. Otherwise using both orientations and continuity gives equality for all pairs at arc distance >π/2. Every point has a neighborhood with a common point near its antipode more than π/2 distant from all its points. Thus f would be locally constant, hence constant by connectedness, impossible.

For a near pair x,y we have f(x)−f(y)≥h−s−t by the chord-Lipschitz bound; hence

RD−[RΔ−(f(x)−f(y))]≥h+(Rη−1)(s+t)≥h.

Its signed slope for Rg_ab−f is ≤R−h/2 since D≤2. For a remote pair the deficit is at least (Rβ−1)D, by f(x)−f(y)≥−D. The supremum over all ordered pairs (both orientations included) gives ||Rg_ab−f||≤R−min(h/2,Rβ−1)<R. The balls all have radius R and omit zero since ||Rg_ab||=R. If strict individual distance from zero is desired, replace each by smaller concentric balls of radii R−1/j>0. ∎

## Supplement: a geometry sufficient condition for Q3.14

Let Y be a real Banach space. Suppose a countable Γ⊂S_Y separates nonzero functionals positively (each nonzero φ∈Y* has φ(x)>0 at some x∈Γ). Suppose for each x there is g_x∈S_Y* and a common c>0 with 1−g_x(y)≥c||y−x|| for all y∈B_Y. Then Y* has SBCP. For φ∈S_Y* choose such x and R≥1/c. For any y∈B_Y, Rg_x(y)−φ(y)≤R−φ(x)−(Rc−1)||y−x||≤R−φ(x). Symmetry bounds the norm, so the countable balls B(Rg_x,R) cover.

For Y=F(T), let Γ be the oriented molecules m_ab=(δ_a−δ_b)/d(a,b) above. For a near pair, ||m_xy−m_ab||≤2(s+t)/D by the triangle inequality and |D−D_L|≤s+t. The local slope gap gives 1−g_ab(m_xy)≥(η/2)||m_xy−m_ab||; remotely the analogous estimate with β/2 follows from both molecules having norm one. Convexity/closure extend to B_Y, the closed convex hull of all molecules; positive separation was proved above. By source Theorem 5.2 this circle fails UBCP; the condition is genuinely distinct from the source's UBCP criteria, which require a stronger geometry. Supplement, not separately counted.

## Audit

Source Q5.5 and Definitions 2.5–2.7 verified. Theorem 5.2 already gives bc=1 and failure of UBCP, not SBCP. Actual WRS paper/answer catalogs, TR full directory, three repository tables, and public exact searches found no matching prior answer; independent public catalog Q4124 still lists it as open. Candidate paper proof awaiting outside review; not Lean checked.
