# Explicit distributions for four mesh patterns on separable permutations

We give compact generating functions for the increasing members of S3, S6, S81 and S97 in Tables 3–5 of [Gao–Kitaev–Li–Li](https://arxiv.org/pdf/2610.08865v1#page=11). Write C = {(0,0),(0,2),(2,0),(2,2)} in the authors' mesh coordinates. S6 uses C, and S3 uses C ∪ {(1,1)}. Symmetries give the corresponding decreasing distributions. These formulas strengthen the [previous uniform exact recurrence](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/MeshPattern/GaoDistributions.html): for each of S3 and S6 only record-count series and a single product transform are needed, and the S3 and S6 series are not D-finite in the length variable. For S81 and S97 we obtain algebraic formulas. We do not claim priority for exact enumeration by recurrence.

For series U(z,u), V(z,u) whose coefficients in z are polynomials in u, define
[
mathcal P_q(U,V)=sum_{i,jge 0}q^{ij}[u^i]U(z,u)[u^j]V(z,u).
]
The generating functions below include the empty permutation. Let K be the ordinary series of nonempty sum-indecomposable separable permutations, and S=K/(1-K) the series of all nonempty separable permutations. The unique choice K in zℚ[[z]] satisfies K=z+K²/(1-K). Define D and B by the unique formal solution
[
D=zu+B^2/(1-B),qquad B=zu+DS.
]
Define H=K-z+zu and E=zu+H²/(1-H). Then the two full distributions are
[
F_6=1+K+mathcal P_q(D,D)/(1-K),qquad
F_3=1+S+mathcal P_q(E,E)-E(z,1)^2.
]

## Proof

Every nonsingleton separable permutation has either a unique direct-sum decomposition into a sequence of at least two sum-indecomposable factors, or a unique skew-sum decomposition into a sequence of at least two skew-indecomposable factors, but not both. Direct sums concatenate blocks with increasing value intervals; skew sums use decreasing value intervals. Complement exchanges the indecomposable classes, yielding K=z+K²/(1-K).

For either mesh pattern an increasing pair within one root factor is impossible: another factor occupies one of the four shaded corners. Pairs across a skew root are decreasing. At a direct root, a candidate pair must span the first and last factors, since any factor earlier than both lies in the southwest corner, and any later factor lies in the northeast corner.

For S6 there is no restriction on intervening factors. The first endpoint must be a left-to-right minimum of the first factor, since all earlier entries of that factor below the endpoint would be in the southwest corner. The last endpoint must be a right-to-left maximum of the last factor, by the northeast condition. All other corner restrictions are then automatic. Reverse-complement preserves sum-indecomposability and exchanges the two record statistics. Thus the count of occurrences is the product of the two boundary record counts. In a skew sum all left-to-right minimum records of each factor remain records. In a direct sum only left-to-right records of the first factor remain records. Weighting by these records gives the stated equations for D (sum-indecomposable) and B (skew-indecomposable). The middle direct factors contribute 1/(1-K), while the permutations with no direct root contribute 1+K. This gives F₆.

For S3 the shaded center prohibits any middle factor. It additionally prohibits an entry after the first endpoint in the first factor that is above that endpoint, and an entry before the last endpoint in the last factor that is below it. Thus both endpoints must simultaneously be left-to-right minima and right-to-left maxima in their respective factors. A point has both properties iff all its predecessors are above it and all its successors below it. Equivalently it is a singleton factor in the canonical skew decomposition (take the singleton itself for length 1): the two indicated inequalities are exactly the two skew cuts immediately adjacent to it, with an end cut allowed. In a skew root the statistic is therefore the number of singleton factors. Marking each singleton by u gives H and hence E for the sum-indecomposable class. Among all nonempty permutations, only the direct root with exactly two factors needs a correction to weight 1, yielding F₃.

## Non-D-finiteness

For either series, the direct sum of two decreasing blocks of length m has m² occurrences at length 2m. Thus the coefficient of z^(2m) has degree at least m² in q. If a sequence of polynomials in q is P-recursive over ℚ(q), clear denominators to write a recurrence with coefficients in ℚ[n,q]. Its leading coefficient is nonzero as a polynomial in q for all sufficiently large integer n. Solving for the latest term bounds its q-degree by the maximum degree of the earlier terms plus a fixed constant (the maximum q-degree of the recurrence coefficients); degree here can be measured at infinity for rational functions. Iteration gives degree O(n), a contradiction. Hence neither series is D-finite over ℚ(q) in z. The same argument does not assert non-D-finiteness for every specialized q (for example q=1 gives the ordinary separable-permutation series).

As checks, the coefficients of z³ are 4+2q² and 3+q+2q² for S3 and S6, and those of z⁴ are 15+4q+2q³+q⁴ and 11+2q+6q²+2q³+q⁴, respectively.

## An algebraic formula for S81

For the increasing pattern with shading R={(0,0),(1,1),(1,2),(2,0)} (S81, in the S81–S84 frame), the full length–occurrence generating function including the empty permutation is instead algebraic:
[
F_{81}=1+(1+S)left(z+rac{Szq}{1-(1+S)(K-z+zq)}
ight).
]

Let o be its occurrence count and s the number of singleton factors in the canonical skew decomposition (s=1 for a singleton, and s=0 for a nonsingleton skew-indecomposable permutation). In a direct sum A₁⊕…⊕Aₖ only A₁ can contain internal occurrences: an earlier block supplies a point in (0,0), and later blocks contribute only (2,2). A cross-factor occurrence must start in A₁ for the same reason and end in A₂, since an intervening block would hit (1,1). Its first endpoint must be a left-to-right minimum and a right-to-left maximum of A₁; its second endpoint must be the first point in A₂, since preceding points of A₂ hit (1,1) or (1,2). Conversely these requirements avoid all four shaded cells. Thus o=o(A₁)+s(A₁). In a skew sum B₁⊖…⊖Bₖ, only internal increasing pairs can occur, and only in Bₖ: a later skew factor hits (2,0) while all earlier factors are in (0,2). Thus o=o(Bₖ).

Let P(z,q,u) count nonempty sum-indecomposables by (o,s), and Q(z,q) count nonempty skew-indecomposables by o. With H=K-z+zu as above we get
[
P=zu+rac{H}{1-H}(Q-z+zu),qquad Q=z+SP(z,q,q).
]
In the first equation all skew factors other than the last only contribute length and singleton marks; in the second only the first direct factor contributes o+s, and the remaining nonempty list contributes S. Substituting gives the displayed expression for Q, and summing both classes with the singleton counted once gives F₈₁. Symmetries give the rest of the frame, without assuming equality of the joint statistics.

## An algebraic formula for S97

For the increasing pattern with shading R={(0,1),(1,0),(1,1),(2,1)} (S97, in the S97–S100 frame), let P and Q be the nonempty sum- and skew-indecomposable generating series weighted by occurrences. Put C=P-z+qz. Then
[
P=z+rac{Q^2}{1-Q},qquad Q=z+rac{PC}{1-C},qquad F_{97}=1+rac{P}{1-C}.
]
The system has the unique solution P,Q with zero constant coefficients, by recursion in z, and substitution gives an algebraic equation for P.

Indeed the entire middle row is shaded, so the values must be consecutive. There is no shaded corner, hence within-factor occurrences always survive. In a skew sum there are no increasing cross-factor occurrences. In a direct sum an increasing consecutive-value pair can cross only from some factor to the next one, and its two endpoints must be the maximum of the former and minimum of the latter. There may be no intervening point below the first endpoint; this is equivalent to the maximum being last in its own factor. The points before the minimum in the next factor are above the second endpoint, which is allowed. A sum-indecomposable factor has its maximum last only if it is a singleton, since otherwise one can split off the maximum as a direct summand. Thus each singleton except the last factor contributes precisely one cross occurrence. This weights every nonfinal factor by C and the final factor by P. It gives the equations and the required distribution. Symmetries give the remaining patterns of the frame.

## D-finiteness classification of the frames without an enumeration formula

The frames with blank enumeration references in Tables 3–5 have representatives S3, S4, S6, S7, S8, S15, S81, S85, S89, S93, S97, S101 and S109. (The paper's abstract gives 14; the claim here is restricted to these 13 explicitly listed frames.) Of these representatives exactly S81 and S97 have D-finite length–occurrence series over ℚ(q), and both are algebraic by the formulas above.

For the others it suffices to exhibit Ω(m²) occurrences at length 2m by the degree argument already given. Write Iₘ and Dₘ for the increasing and decreasing permutations of length m.

| Representatives | Witness | Verification |
|---|---|---|
| S4, S8, S15, S101, S109 | I₂ₘ | For an increasing pair, only cells (0,0), (1,1), (2,2) can contain points. None is shaded for these representatives, so all pairs count. |
| S3, S6, S7, S85, S93 | Dₘ⊕Dₘ | For a cross pair, the only possibly occupied cells are (0,1), (1,0), (1,2), (2,1), all unshaded in these masks. All m² cross pairs count. |
| S89 | Dₘ⊕Iₘ | For a cross pair, the only possibly occupied cells are (0,1), (1,0), (1,1), (2,2), all unshaded in this mask. All m² cross pairs count. |

The coordinate claims follow by considering entries before and after the chosen endpoint separately in each block. The symmetry operations in the source preserve each univariate occurrence distribution, giving the same classification for the other members of each frame. As independent checks the four explicit formulas' decomposition rules agree with literal mesh counting on every separable permutation through length 8; at length 6 the coefficient vectors, ordered by q-degree, are (90,197,76,24,6,1) for S81 and (42,126,140,70,15,1) for S97.
