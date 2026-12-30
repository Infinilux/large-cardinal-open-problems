# Eccentricity in real polyhedral Banach spaces

Source: Peralta–Saavedra, [Double spheres, measures of eccentricity, partial isometries and tripotents](https://arxiv.org/abs/2612.39683), Problem 10.3, the explicit infinite-dimensional real polyhedral case. We prove a strict pointwise bound and attain every allowable value across that class.

Let X be real polyhedral (the ball in every finite-dimensional subspace is a polytope), x∈S_X, J(x)={f∈S_{X*}:f(x)=1}, and L=∩_{f∈J(x)}ker f, a closed subspace of X. By the source's Proposition 2.20 the double sphere of x is its minimal face in B_X. Its eccentricity ρ_X(x) is the supremum over that face of ||y−x||.

**Theorem.** Each such face is B_X∩(x+L), and contains a relative norm neighborhood of x in x+L. In particular ρ_X(x)<2 at every x, even in infinite dimension. The values that occur across infinite-dimensional real polyhedral spaces are exactly [0,2); zero distinguishes the extreme points.

For any v∈L, on the two-dimensional space span{x,v} the norm is the maximum of finitely many linear functionals by polyhedrality (the one-dimensional or zero-direction case is immediate). Every functional active at x extends by Hahn–Banach to J(x), and hence vanishes on v. All inactive functionals have positive slack at x. Taking t>0 sufficiently small gives x±tv∈B_X. Therefore the closed convex symmetric subsets
    C_n={v∈L : x±v/n∈B_X}, n≥1
cover L. By Baire some C_n has relative interior; convexity and symmetry imply it contains a neighborhood of zero in L. Thus choose δ>0 with x+δB_L⊂B_X. Each y in the minimal face satisfies f(y)=1 for all f∈J(x), so y−x∈L. Conversely if y∈B_X∩(x+L), then a short segment from x in the opposite direction to y also belongs to B_X by the δ-ball. Consequently x lies in the open segment between y and a point of B_X, so y belongs to its minimal face. This establishes the equality and relative neighborhood claim.

For such y, write D=||x−y||≤2 and choose f'∈S_{X*} with f'(x−y)=D (Hahn–Banach). Since f'(y)≥−1, f'(x)≥D−1. Put t=δ/2 and z=x+t(x−y)∈B_X by the neighborhood estimate. Then
    1≥f'(z)=f'(x)+tD≥(1+t)D−1.
Therefore ρ_X(x)≤2/(1+δ/2)<2, including the possibility that the original supremum is not attained. It is zero exactly when the minimal face is a singleton, i.e. x is extreme.

For the sharp range, first let 0<r<1 and take a centrally symmetric planar unit ball with vertices (1,r),(1,−r),(−1,r),(−1,−r),(0,1),(0,−1), with x=(1,0). Its minimal face is the vertical segment from (1,−r) to (1,r); the norm of (0,u) equals |u|, so ρ(x)=r. For r=0 take the diamond and x=(1,0). For 1≤r<2 take the square unit ball (ℓ∞² norm) and x=(1,r−1); the minimal face is the full vertical side and the largest distance along that side is r.

Embed each planar example F as the first summand of F⊕₁ c₀, an infinite-dimensional real polyhedral space: on a finite-dimensional subspace of c₀ only finitely many coordinates are needed to compute its norm (compactness of the unit sphere and uniform decay of its coordinate tails); hence on a finite-dimensional subspace of the sum the norm, a sum of two finite maxima of linear functionals, is again a finite maximum. At (x,0) the minimal face is precisely face_F(x)×{0}, since a norm-one supporting functional on F attains at most ||u||_F and equality for (u,v) in the sum ball forces v=0. Thus the eccentricity is unchanged. This realizes every r in [0,2) and proves the range.

This settles the expressly posed polyhedral subclass of Problem 10.3, not a classification of all other Banach spaces. External review and priority remain pending.


## One space realizing the whole interval

In fact take X=R⊕c₀ with indices n≥0, r_n=2^{-n}, and any fixed numbers 0<d_m≤1/2. For x∈c₀ write D_n(x)=sup_{m≠n}d_m|x_m|, and use the equivalent complete norm
    N(t,x)=max(|t|, ||x||∞, |t|+sup_n(1−r_n)|x_n|,
              sup_n(|x_n|+D_n(x))).
On each finite-dimensional coordinate image Y⊂c₀ the uniform tail estimate |x_n|≤||x||∞/4 holds for all sufficiently large n uniformly in x∈Y. Then |x_n|+D_n(x)≤3||x||∞/4 in the tail. For the finitely many remaining n each D_n is a continuous seminorm given by a bounded-weight coordinate supremum; by compactness of the unit sphere of the finite-dimensional quotient by its kernel and uniform coordinate tails it is a maximum of finitely many coordinate functionals and their negatives on Y. Equivalently apply the finite-dimensional c₀ norm argument to the image under the weighted coordinate-deletion map. The other weighted supremum is handled identically. The restriction of N to any finite-dimensional subspace is therefore a finite maximum of linear functionals. Thus this X is polyhedral.

The exposed face defined by x_n=1 in the N-unit ball consists exactly of the points (t,e_n) with |t|≤r_n. The term |x_n|+D_n(x) forces all other coordinates to vanish; the weighted term forces the indicated bound on t; and conversely those points have N=1. At an interior point of this interval its minimal face is the whole interval, so its eccentricity is r_n+|t| (pure scalar directions have norm |t|). The endpoints are extreme and contribute zero. For n=0,1,... the intervals [r_n,2r_n) cover (0,2), and the universal strict bound proved above excludes 2. Hence this single infinite-dimensional real polyhedral space has range [0,2).
