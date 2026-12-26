# A plane-concentration obstruction (partial result for Problem 5.1)

Source: Kalmanovich–Nivasch, *Line-all-even sets in all dimensions*, [Problem 5.1](https://arxiv.org/pdf/2612.11566#page=8). This does not determine the minimum cardinality.

**Proposition.** A finite noncoplanar line-all-even set (S) in three-dimensional real affine space has at least three points outside every plane.

Here line-all-even means that for every direction the number of occupied parallel lines is even. A generic direction shows that (n=|S|) is even. Let (P) be the points in a plane, written in coordinates as (z=0). If there is just one external point, its direction to any point of (P) gives exactly one collision of two points and therefore (n-1) occupied lines, a contradiction.

Suppose there are exactly two external points (a=(a',A)) and (b=(b',B)), where (A,B\ne0). A nonhorizontal secant direction can be represented by its horizontal slope (v), using direction vector ((v,1)). Define finite sets
```
D_a = {(a'-p')/A : p in P},
D_b = {(b'-p')/B : p in P}.
```
Consider first the case (A=B). The direction of (ab) is horizontal, so for each nonhorizontal direction the reduction in the number of occupied lines is precisely the number of occurrences in (D_a,D_b). Parity forces (D_a=D_b). Consequently (P') is invariant under translation by (a'-b'). A nonempty finite set cannot be invariant under a nonzero translation; this contradicts (a\ne b).

Now let (A\ne B). The direction of (ab) must also meet (P) on the very same line: otherwise this direction has precisely one collision (the pair (a,b)). Indeed, any other line in this direction containing a pair would have to contain at least one of (a,b), since the direction is nonhorizontal. Let (c\in P\cap ab). In this direction the triple (a,b,c) contributes a reduction of two. For every other nonhorizontal direction the same parity argument as before forces equality of its membership in (D_a,D_b). Thus (D_a=D_b) again.

The equality gives the affine map (p'\mapsto b'-(B/A)(a'-p')) as a permutation of (P'). It fixes (c') and is the homothety with ratio (B/A) about (c'). Since (P') has positive diameter (noncoplanarity requires at least two distinct points in (P)), comparison of diameters implies (|B/A|=1). As (B\ne A), the ratio is (-1). Hence (P') is centrally symmetric about its member (c'), implying that (|P|) is odd. But (|P|=n-2) is even. Contradiction.

For a hypothetical 10-point example, each plane therefore contains at most seven points. This is a structural restriction, not a proof that 10 points are impossible. No classification of the remaining configurations is claimed. The other open issues in Section 5 remain distinct.
