# Exact circular Dunkl–Williams constant of the complex ℓ¹ plane

Source: Li–Zhao–Li, [A circular Dunkl–Williams constant in complex Banach spaces](https://arxiv.org/pdf/2612.38658#page=55), §7 first question: is the lower bound of equation (11) sharp? Yes.

For unit vectors u,v in complex ℓ₁² write M_r=max_{|ζ|=1}||u+rζv||₁. The source defines DWC as the supremum of (1+r)M₁/M_r over u,v and 0≤r≤1. It already proves the lower bound
\[
 (1+d)\sqrt{2-d^2}\le DWC(\ell_1^2),\qquad d=(\sqrt{17}-1)/4.
\]
We prove the reverse inequality.

By the elementary dual formula for the ℓ₁ norm (align two coordinate phases) and exchanging two maxima,
\[
 M_r=\max_{|\eta|=1}(A(\eta)+r B(\eta)),\quad
 A(\eta)=|u_1+\eta u_2|,\ B(\eta)=|v_1+\eta v_2|.
\]
The squares A²,B² on the unit circle extend as affine functions to the closed real unit disk in the coordinates Re η, Im η. These extensions are nonnegative on the disk. From any interior point of the disk there is a nonzero real direction along which both affine functions are nondecreasing (intersection of two closed linear half-planes through zero); move along this direction until reaching the boundary. Thus the maximum on the disk of any nonnegative weighted sum of their square roots is the same as on the circle.

Choose a maximizing η for M₁ and write a=A(η), b=B(η), with 0≤a,b≤1 and M₁=a+b. There exists another circle point where A=1, by aligning u's coordinates. On the disk segment between these points, with weight t² on the M₁ point and t∈[0,1], the affine extensions give
\[
 M_r\ \ge\ \max_{0\le t\le1}
       \big(\sqrt{1-(1-a^2)t^2}+rbt\big).                          \tag{1}
\]
Indeed the other point's B² is nonnegative, so the square root there at least bt. The disk-to-circle maximum justifies using (1) even for interior convex combinations.

If a≥b, M_r≥a+rb gives (1+r)(a+b)/M_r≤2. Otherwise b>a, and necessarily a>0: if a=0, the right side of (1) at r=1 and t<1 sufficiently close to one is strictly above b, contradicting M₁=b. Put c=(1-a²)/b²>0 and r₀=(1-a²)/(ab). For r≤r₀, the unconstrained circular Cauchy maximum of (1) is feasible, and equals √(1+r²/c). (Set s=√(1−a²)t and maximize √(1−s²)+(r/√c)s; the maximizing t is ≤1 precisely when r≤r₀.) Thus
\[
 (1+r)M_1/M_r \le(a+b)\sqrt{1+c}
\]
by Cauchy–Schwarz. If r>r₀, use M_r≥a+rb. The quotient (1+r)(a+b)/(a+rb) decreases in r because b>a, and at r=r₀ the two bounds in (1) agree. It is therefore also at most (a+b)√(1+c). If r₀>1 this second case never occurs.

Finally write e=a/b∈[0,1]. Then
\[
 (a+b)\sqrt{1+c}=(1+e)\sqrt{1+b^2(1-e^2)}
 \le(1+e)\sqrt{2-e^2}.
\]
The last function has its maximum on [0,1] at the unique interior critical point satisfying 2−e−2e²=0, namely d=(√17−1)/4 (both endpoints are smaller). Taking the supremum proves
\[
 \boxed{DWC(\ell_1^2)=(1+d)\sqrt{2-d^2}.}
\]
This settles the original lower-bound sharpness question over the complex scalars, not merely for real phase choices or numerically optimized pairs. External review and priority pending.


## Literature correction (2026-12-27)

The exact value for complex ℓ¹₂ also appears in the earlier public [WRS-P012528, v1 (26 December 2026)](https://worldresearchstate.com/research/papers/WRS-P012528/v/1/#answer-b9ace980bb551de4e286), with a stronger equality classification. The independent proof recorded here is retained and reclassified as known, rather than a new solution to §7's first question.
