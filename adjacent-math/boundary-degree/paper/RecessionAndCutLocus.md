# Recession conditions preventing escaping solutions; a cut-locus alternative

Supplement to Nguyen Nhat Huy–Doan Quang Tien, *Degree theory and its applications: zeros of continuous maps under a boundary sign condition*, [arXiv:2612.41146v1, Questions 7 and 8](https://arxiv.org/pdf/2612.41146v1#page=63). These are direct geometric consequences and extensions of existing results. We distinguish the precise asymptotic subclass in Q7 from the broader geometric classification still requested in Q8.

## 1. Robust exclusion of the radial escape alternative in Q7

Let C be closed convex unbounded in R^n with nonempty interior and 0∈C, let R be the recession cone of C, and retain the original continuous boundary sign map f. Suppose a:(0,∞)→(0,∞) is continuous and g:S^{n−1}→R^n is continuous with
    ||f(x)/a(||x||)−g(x/||x||)||→0
uniformly as x∈C, ||x||→∞. Then the following three conditions are equivalent.

(i) Every d∈R∩S^{n−1} satisfies g(d)∉[0,∞)d.

(ii) There exist R₀,δ>0 such that for every interior x of C with ||x||≥R₀,
    dist(f(x)/a(||x||), [0,∞)x/||x||)≥δ.

(iii) For every continuous perturbation h:C→R^n satisfying h(x)/a(||x||)→0 as ||x||→∞, there is a threshold (depending on h) beyond which no interior x satisfies f(x)+h(x)=λx for λ>0. It is equivalent to restrict (iii) to h vanishing on ∂C and in a neighborhood of 0.

This is an exact robust criterion within the stated asymptotic class. In particular it excludes Proposition 8.50(c) of the source, so that one of its other alternatives holds. A useful special case is f(x)=Ax+o(||x||), with a(r)=r: the criterion is that A have no nonnegative real eigenvalue with a nonzero eigenvector in R.

**Proof.** Every limit direction d of a sequence x_j∈C with ||x_j||→∞ lies in R: for p∈C and t≥0, convexity gives (1−t/||x_j||)p+(t/||x_j||)x_j∈C eventually and the limit is p+td. Conversely, for p interior and d∈R∩S the points p+td are all interior and their normalized directions tend to d. The function of d and v given by dist(v,[0,∞)d) is continuous. By compactness of the unit sphere, the uniform asymptotic condition proves (i)⇔(ii). The implication (ii)⇒(iii) is immediate from the triangle inequality.

If (ii) fails, choose interior x_j with rapidly increasing norms and normalized ray distances tending to zero. Let d_j=x_j/||x_j|| and choose λ_j>0 with
    ||λ_j d_j−f(x_j)/a(||x_j||)||→0
(using the positive ray, whose closure is the nonnegative ray). Choose disjoint small open balls about x_j contained in int C, escaping every bounded set, and nonnegative continuous bumps β_j supported in them with β_j(x_j)=1 and β_j≤1. Define
    h(x)=a(||x||) Σ_j β_j(x) [λ_j d_j−f(x_j)/a(||x_j||)]
away from 0, with h=0 near 0. The disjoint locally finite supports ensure continuity; the normalized error tends to zero. It vanishes on ∂C, yet f(x_j)+h(x_j)=a(||x_j||)λ_j d_j is a strictly positive multiple of x_j at arbitrarily large norms. This contradicts (iii), including its restricted version. If C has empty interior the interior radial escape alternative is already impossible. 

The source cites the known theory of exceptional families for variational inequalities. The proof is a precise recession-direction adaptation to its particular radial alternative, not a claim to invent that general theory.

## 2. A general cut-locus trichotomy for Q8

Let M be complete Riemannian, C compact containing o, and V continuous tangent satisfying the sign of Q8 along **every** minimizing geodesic from a boundary point to o. Work in the connected component of o, since any zeros there suffice. Then at least one of the following holds:
* V has a zero in C;
* V(o) is nonzero and pairs nonpositively with every limiting direction of C at o in normal coordinates;
* there is x∈int C∩Cut(o) and a minimizing geodesic σ from x to o with ⟨V(x),σ̇(0)⟩<0.

In particular, the original dichotomy holds unchanged whenever C∩Cut(o)⊆∂C, or whenever the same minimizing-geodesic sign also holds at all interior cut points. No global injectivity of the exponential map is needed.

**Proof.** Let D={u∈T_oM:exp_o(u)∈C, ||u||=d(o,exp_o(u))}; it is closed bounded and hence compact, by continuity of the exponential and distance and compactness of C. It contains 0. For each u∈D parallel-transport V(exp_o u) backwards along the geodesic t↦exp_o(tu) to a vector W(u) at o. Continuous dependence of parallel transport on the initial vector gives a continuous W even at cut or conjugate vectors. Its zeros are exactly preimages of zeros of V, and W(0)=V(o).

If u∈∂D with x=exp_o(u)∈∂C, reversing the minimizing geodesic gives ⟨u,W(u)⟩≤0 by the boundary sign. If u maps to an interior point x which is not a cut point, the open minimizing star domain and continuity of the exponential make u interior to D, impossible. Hence any failure of the Euclidean sign on ∂D gives precisely the third alternative. If that alternative fails, apply the source's Theorem 8.3 to compact D and W. Its zero alternative gives the first. Its limiting-direction alternative gives the second, since in an injectivity neighborhood of o the minimizing exponential preimage is exactly the usual normal-coordinate preimage of C. This establishes the trichotomy.

For a smooth closed geodesic ball with boundary disjoint from Cut(o), even if there are interior cut points, the boundary sign is equivalent to pointing weakly inward there. A nonzero boundary field is homotopic through nonzero fields to the inward normal. Relative Poincaré–Hopf gives the total index of any isolated interior zeros as (-1)^n χ(C). For a manifold with boundary the relative Euler obstruction is also the only obstruction to a nonvanishing extension of that boundary field (the sphere fiber is (n−2)-connected, and the top-dimensional local-coefficient obstruction evaluates to the index sum). Thus a zero-free admissible field exists exactly when χ(C)=0, with the statement understood componentwise if necessary. For balls, which are connected, this exhibits additional sets where the original conclusion holds despite interior cut points.

The general classification of *all* compact C for which the original dichotomy holds unchanged is not claimed. This is a partial answer to Q8 together with the full general trichotomy and a complete smooth-ball subclass. Neither it nor the Q7 asymptotic class is counted here as a complete answer to every original unrestricted problem. The stated ingredients are classical and the paper itself warns that it does not assert historical novelty of all nine questions.
