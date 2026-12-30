# Counterexamples to inheritance of DSP by continuous and Bochner functions (Problems 10.4 and 10.7)

Source: Peralta–Saavedra, [Double spheres, measures of eccentricity, partial isometries and tripotents](https://arxiv.org/pdf/2612.39683#page=61), Problems 10.4 and 10.7. Both answers are **negative**. A single real nonseparable Banach space with nonempty extreme-point set and the DSP fails both conclusions, with \(K=S^1\) and completed normalized arclength measure on \(S^1\), simultaneously for every \(1<p\le\infty\).

For \(u\in S_E\) set \(A_E(u)=\{v\in S_E:\|u-v\|=2\}\). DSP means that for every extreme point \(u\) of the closed unit ball, any \(b\in S_E\) at distance 2 from all \(v\in A_E(u)\) equals \(u\). By the antipode \(-u\) and the triangle inequality, the same condition using \(b\in B_E\) is equivalent.

## 1. A space with no extreme points but an extreme moving function

Let \(I=S^1/\{\pm1\}\) be the set of unoriented Euclidean unit directions, fix a unit representative \(e_i\) for each \(i\), and take the real vector space
\[
 E_0=\mathbb R^2\oplus\ell_1(I,c_0).
\]
For \(z=(z_i)\), write \(s=\sum_i\|z_i\|_\infty\). Give \(E_0\) the norm whose ball consists of the pairs \((x,z)\) for which there exist real \(r_i\), \(|r_i|\le\|z_i\|_\infty\), such that
\[
 s+\left|x-\sum_i r_ie_i\right|_2\le1.
 \tag{1}
\]
We verify this definition. Symmetry and absorption are immediate; the ball contains the usual sum-norm unit ball (take \(r_i=0\)) and is bounded since \(s\le1\) and \(|x|_2\le1\). For convexity take the weighted average of witnesses for two ball elements. The averaged coefficients \(\tilde r_i\) may exceed the new coordinate bounds \(\|z_i\|\); clamp them to these intervals. The sum of the absolute changes is at most the weighted average of the old values of \(s\) minus the new \(s\), by the triangle inequality coordinatewise. This exactly pays for the increase in the Euclidean residual in (1). For closure take a convergent sequence of ball elements. The union of its supports and of the limit support is countable; witnesses have uniformly small tails by convergence in the original \(\ell_1\) norm. A diagonal subsequence converges in each witness coordinate, and the uniform tail bound gives convergence of their sums in \(\mathbb R^2\). Thus (1) passes to the limit. The symmetric closed convex absorbing bounded ball gives an equivalent complete norm.

There are no extreme points in \(B_{E_0}\). If some \(z_i\ne0\), perturb in a sufficiently far coordinate of that \(c_0\) summand with both signs, leaving its supremum norm unchanged: the norm is attained at a different coordinate and the chosen coordinate has modulus strictly less than the norm. This preserves (1) with the same witness. If \(z=0\) and \(|x|<1\), perturb \(x\) within the disk. If \(z=0\) and \(|x|=1\), add and subtract a nonzero vector of small norm \(\delta<1\) in summand \(i=[x]\); choose \(r_i=\pm\delta\) with sign making \(r_i e_i=\delta x\) in each perturbed pair. Both satisfy (1).

There is nevertheless an extreme continuous function
\[
 F:S^1\to B_{E_0},\qquad F(t)=(t,0).
\]
The projection onto \(\mathbb R^2\) maps the ball into its Euclidean disk, and \(\|F(t)\|=1\). Moreover, if \((t,z)\) belongs to the ball for \(t\in S^1\), taking scalar product with \(t\) in (1) shows
\[
 1\le(1-s)+\sum_i\|z_i\|\,|\langle t,e_i\rangle|\le1.
\]
Equality forces \(z_i=0\) unless \(i=[t]\). If \(F\) is the midpoint of two continuous unit-ball functions, strict convexity of the Euclidean disk forces their first coordinates to equal \(t\) at every \(t\); their second coordinates can only be supported in \([t]\). Every such continuous second-coordinate function is zero: at a fixed \(t\), take a sequence \(t_k\to t\) with \([t_k]\ne[t]\); the \(\ell_1\) distance from its value at \(t_k\) to its value at \(t\) is at least the norm of the latter. Thus \(F\) is extreme in \(B_{C(S^1,E_0)}\).

For completed probability arclength measure \(\mu\), \(F\) is also extreme in every \(B_{L^p(\mu,E_0)}\), \(1<p\le\infty\). For \(p<\infty\), a representation \(F=(G+H)/2\) with both norms at most 1 implies
\[
 1=\|F\|_p\le \|(\|G(\cdot)\|+\|H(\cdot)\|)/2\|_p
 \le (\|G\|_p+\|H\|_p)/2\le1 .
\]
Strict convexity of scalar \(L^p\) makes the scalar norm functions identical, and equality in the initial pointwise inequality makes both equal to 1 a.e. For \(p=\infty\) the unit-ball pointwise bounds are immediate. The disk argument then applies a.e. A strongly measurable \(\ell_1(I,c_0)\)-valued function is a.e. supported on a fixed countable subset \(J\subset I\): this holds for the countable union of supports of the values of its approximating simple functions, and the corresponding subspace is closed. Each \([t]=i\in J\) fiber has two points and measure zero. Hence the second coordinates vanish a.e.

## 2. A two-dimensional bad factor

Let \(Y\) be the real plane with unit ball equal to the Minkowski sum of the Euclidean disk and the vertical segment \([-e_2,e_2]\). Set \(y=(1,1)\), \(b=(1,0)\). Both are in the unit sphere, and \(y\) is extreme as an endpoint of an exposed vertical segment. Its unique norming functional is the first coordinate: a norming functional \((\alpha,\beta)\) must satisfy \(\sqrt{\alpha^2+\beta^2}+|\beta|=\alpha+\beta\); hence \(\beta=0,\alpha>0\), with normalization \(\alpha=1\). If \(v\in A_Y(y)\), a norming functional for \(y-v\) norms both \(y\) and \(-v\). Thus \(v_1=-1\), and \(\|b-v\|=2\). Compactness of \(B_Y\) also implies
\[
 v_n\in B_Y,\quad\|y-v_n\|\to2\ \Longrightarrow\
 \|b-v_n\|\to2,\quad (v_n)_1\to-1 .
 \tag{2}
\]
Consequently \(Y\) fails DSP.

Put \(W=E_0\oplus_\infty Y\). Its unit ball is a product and has no extreme points. To avoid a vacuous positive hypothesis, take
\[
 X=W\oplus_1\mathbb R.
\]
The only extreme points of \(B_X\) are \(u_\pm=(0,\pm1)\). Indeed if both summands are nonzero a point of norm 1 splits as a nontrivial convex combination of the normalized summands. If in \(W\) alone, it is not extreme; the two scalar endpoints are extreme by the norm bound. Interior points cannot be extreme. The space \(X\) has DSP. By symmetry consider \(u_+\). If \((w,a)\in B_X\) is distance 2 from every antipode of \(u_+\), distance 2 to \(u_-\) implies \(a\ge0\) and \(\|w\|+a=1\). If \(w\ne0\), the antipode \((w/\|w\|,0)\) has distance \(1-\|w\|+a=2a<2\) from \((w,a)\), a contradiction. Thus \(w=0,a=1\). The space is nonseparable by its uncountably many summands.

## 3. The function-space counterexamples

Consider the two continuous functions
\[
 e(t)=((F(t),y),0),\qquad a(t)=((F(t),b),0).
\]
Their values have norm 1 and they are different. The function \(e\) is extreme in the balls of both \(C(S^1,X)\) and \(L^p(\mu,X)\), \(1<p\le\infty\). To verify, take a hypothetical midpoint decomposition. In the continuous and \(L^\infty\) cases the pointwise bounds are available (everywhere or a.e.); for finite \(p>1\) the preceding scalar equality argument gives them a.e. The Euclidean disk first coordinates must equal \(t\) in both terms, so their \(E_0\) norms are at least 1. Hence their scalar summands in \(X\) vanish and their \(W\) coordinates have norm 1. Extremality of the \(Y\)-coordinate \(y\) and the moving-support argument of Section 1 force the entire decomposition to be trivial.

We check the double sphere in all these spaces, including essential suprema not attained. In fact the following uniform approximate implication holds:
\[
 t_n\in S^1,\quad g_n=((h_n,v_n),c_n)\in B_X,\quad
 \|e(t_n)-g_n\|\to2
 \quad\Rightarrow\quad \|a(t_n)-g_n\|\to2 .
 \tag{3}
\]
Let \(s_n=\max(\|h_n\|,\|v_n\|)\), so \(s_n+|c_n|\le1\). The first distance is
\[
 \max(\|F(t_n)-h_n\|,\|y-v_n\|)+|c_n|.
\]
If the first coordinate distance realizes the maximum, it is unchanged on replacing \(e\) by \(a\), so the conclusion follows along those indices. Otherwise, the hypothesis forces \(s_n+|c_n|\to1\) and \(\|y-v_n\|-(1+s_n)\to0\). On any subsequence where \(s_n\to0\), the new distance is at least \(\|b-v_n\|+|c_n|\ge1-s_n+|c_n|\to2\). On a subsequence where \(s_n\ge\delta>0\), write \(u_n=v_n/s_n\in B_Y\). Convexity gives
\[
 \|y-v_n\|\le1-s_n+s_n\|y-u_n\|,
\]
so \(\|y-u_n\|\to2\). By (2), \((u_n)_1\to-1\), and
\[
 \|b-v_n\|\ge |1-s_n(u_n)_1|=1+s_n-o(1).
\]
Adding \(|c_n|\) proves the conclusion. Every subsequence has a further subsequence of one of these forms; the upper bound is 2. This proves (3), and by constant sequences it gives the exact pointwise implication as well.

In \(C(S^1,X)\) an antipode \(g\) of \(e\) realizes distance 2 at some \(t\) by compactness, so the exact implication shows distance 2 from \(a\). In \(L^\infty(\mu,X)\), there are points off the common null exceptional set at which the pointwise distances of \(g\) from \(e\) approach 2, and (3) gives essential supremum 2 for the distance from \(a\). More explicitly, (3) is uniform in \(t,g\), so for every \(\varepsilon>0\) a sufficiently small distance deficit from 2 implies distance \(>2-\varepsilon\) from \(a\); the former inequality holds on a positive-measure set. For \(1<p<\infty\), norm equality \(\|e-g\|_p=2\) implies that both norms are 1 pointwise a.e. and \(\|e(t)-g(t)\|=2\) a.e. by the same scalar strict convexity and equality argument already used. The exact implication gives \(\|a-g\|_p=2\).

Hence \(a\ne e\) belongs to the double sphere of the extreme function \(e\) in all specified function spaces. This supplies complete counterexamples to both Problems 10.4 and 10.7, even with a nonempty extreme-point set in the original DSP space. The construction uses the moving-support phenomenon behind the literature mentioned in source Remark 3.27, but supplies a direct norm and all verifications. It does not settle the reverse implication in Problem 10.8. Independently checked mathematically; external review and formalization pending.
