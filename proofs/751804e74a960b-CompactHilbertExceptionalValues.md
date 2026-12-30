# Exact exceptional values for compact maps on closed bounded Hilbert-space sets

Source: Nguyen–Doan, [arXiv:2612.41146](https://arxiv.org/abs/2612.41146), Question 5, PDF p. 56. We determine the full set of possible values K(0) for continuous compact-image maps K:C→H without fixed points satisfying ⟨x,K(x)⟩≤||x||² on ∂C. H is an arbitrary real Hilbert space, not necessarily separable, and C is closed bounded with 0∈C. Paper proof, external review pending.

## The geometric criterion

Write T=T^w_C(0) for the weak contingent cone in the source and T°={v:⟨v,u⟩≤0 for all u∈T}. For positive integers j, define the compact weak-by-usual-topology set

    A_j = closure_{weak×usual} {
            (x/||x||,||x||) : x∈∂C, 2^(−j−1)≤||x||≤2^(−j+1)
          },

inside the weakly compact closed unit ball of H times the indicated closed positive radial interval. For v∈H define

    D_j(v)=sup_{(u,t)∈A_j, u≠0} (⟨u,v⟩−t)_+/||u||,

with supremum zero for the empty set. Each D_j(v)≤||v||.

**Theorem.** The exact exceptional set is

    {v∈T° minus {0}: lim_{j→∞} D_j(v)=0}.

This criterion depends only on the weak closures of the normalized boundary in small dyadic annuli and the contingent cone; it has no quantification over maps.

## Necessity

If K is as in the question and has no fixed point, Theorem 8.43 in the source yields v=K(0)≠0 and v∈T°. By continuity at 0 define
ε_j=sup{||K(x)−v||:x∈C,||x||≤2^(−j+1)}→0 (finite from relative compactness). For any (u,t)∈A_j, choose a net of boundary points x_λ in its defining annulus with x_λ/||x_λ|| converging weakly to u and ||x_λ||→t. The compact closure of the K-image gives a subnet on which K(x_λ)→y in norm, so ||y−v||≤ε_j. Divide the boundary sign condition by ||x_λ|| and take limits, using boundedness of the normalized boundary vectors and strong convergence of K-values to deduce ⟨u,y⟩≤t. Therefore ⟨u,v⟩−t≤ε_j||u||. This yields D_j(v)≤ε_j→0. The net argument works in nonseparable Hilbert spaces.

## Sufficiency

Fix a nonzero v∈T° with D_j(v)→0. Pick ε_j>D_j(v), positive with ε_j→0. For each (u,t)∈A_j there exists y with ||y−v||<ε_j and ⟨u,y⟩<t: if u=0 use v since t>0; otherwise subtract a vector along u of norm between (⟨u,v⟩−t)_+/||u|| and ε_j. The strict inequality gives an open set in the weak-by-usual topology for that fixed y. By compactness of A_j select finitely many such y_{j,k} with their strict inequalities covering A_j. An empty A_j needs no selected y's.

Since v∈T° is nonzero, there are η>0 and r₀>0 such that every nonzero x∈C with ||x||<r₀ satisfies

    ||x/||x|| − v/||v|||| >= η.

Indeed failure gives a sequence x_l→0 with normalized directions tending in norm to v/||v||. With scaling t_l=||x_l|| this direction belongs to T and pairs positively with v, a contradiction. Choose J sufficiently large that 2^(−J)<r₀ and all ε_j for j≥J are less than η||v||/4 and ||v||/2.

Define I_j=(2^(−j−1),2^(−j+1)) and the metric space
X={x∈C:0<||x||<2^(−J+1)}. For each j≥J include the relatively open subsets

    O_{j,k}={x∈X:||x||∈I_j, ⟨x,y_{j,k}⟩<||x||²}
    O_j^int={x∈X:||x||∈I_j, x∈int_H C}.

Assign values y_{j,k} to the first sets and v to the second. They cover X: every nonzero point in the specified ball lies in some I_j; each such boundary point lies in the defining band of A_j and is covered by the strict inequalities, while interior points have O_j^int. The family is locally finite, since for any positive radius only finitely many I_j intersect a sufficiently small neighborhood, and each level contributes finitely many sets.

Use a continuous partition of unity subordinate to this open cover, for example normalize the locally finite functions distance to the relative complements (take a positive constant if the complement is empty). Define L(x) as the corresponding convex combination of assigned values. At any boundary point only strict-inequality sets have positive weights, so ⟨x,L(x)⟩<||x||². The assigned values approach v uniformly as the relevant j→∞; hence L(x)→v as x→0. Furthermore all assigned values, together with v, form a compact set (each level finite, tails converge uniformly to v). Their closed convex hull in H is norm compact: for any ε>0 approximate this compact set by a finite ε-net, whose finite-dimensional convex hull is compact, and every convex combination lies within ε of that hull; the closed hull is thus totally bounded and complete. Consequently L has relatively compact image. Its values satisfy ||L(x)−v||<sup_{j≥J}ε_j≤η||v||/4 and ||L(x)||>0.

Choose a continuous radial cutoff χ:[0,∞)→[0,1] equal to one near zero and zero on [2^(−J),∞). Set K(0)=v, K(x)=χ(||x||)L(x) for nonzero x in X, and K(x)=0 elsewhere in C. This map is continuous at zero by convergence of L, and at the outer cutoff since χ vanishes before the edge of X and L is bounded. It has relatively compact image (contained in line segments between zero and the compact convex hull above). The sign condition is preserved by multiplying by χ because ||x||²≥0, and is automatic at 0 or where K=0.

No fixed point exists. At x=0, v≠0; if x≠0 and χ=0, K(x)=0≠x. Otherwise ||x||<2^(−J)<r₀. The normalized direction of L differs from v/||v|| by at most 2||L−v||/||v||<η, since normalization of a nonzero vector is bounded in this comparison by twice its error relative to v. A positive scalar χ does not change that direction, whereas x/||x|| is separated by at least η. Thus K(x)≠x.

This completes both implications.

## Checks against the examples

For convex C the polar T° is the usual normal cone and every actual boundary vector ⟨x,v⟩≤0. Weak closures preserve that inequality, giving D_j(v)=0; the constant maps are recovered. For the nonconvex problem's Example 8.44, at suitable radii r in each annulus the weak normalized boundary limit is u=√r e with t=r. Thus for v=s e, s>0, D_j(v)≥(s−√r)_+, which cannot tend to zero. The criterion exactly detects why this polar ray cannot be exceptional.
