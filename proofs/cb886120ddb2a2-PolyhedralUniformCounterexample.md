# An infinite-dimensional real polyhedral Banach space without UDSP (Problem 10.10)

Source: Peralta–Saavedra, [Double spheres, measures of eccentricity, partial isometries and tripotents](https://arxiv.org/pdf/2612.39683#page=62), Problem 10.10. The answer is **negative**, even for an equivalent polyhedral norm on \(\mathbb R\oplus c_0\), with an explicitly exhibited extreme point. The source's Proposition 2.20 already gives DSP for every real polyhedral Banach space; our example shows the uniform property does not follow.

Choose \(0<d_n\le1/2\) with \(d_n\to0\). For \(x\in c_0\) put \(D(x)=\sup_n d_n|x_n|\) and define
\[
 X=\mathbb R\oplus c_0,\qquad
 \|(t,x)\|=\max\{\|x\|_\infty,\ |t|+D(x)\}.
\]
This is an equivalent complete norm: \(D\) is subadditive and homogeneous, and the norm is bounded below by \(\max\{|t|,\|x\|_\infty\}\) and above by \(|t|+\|x\|_\infty\).

**Polyhedrality.** For every finite-dimensional subspace \(L\subset X\), its \(c_0\)-coordinate image \(Y\) is finite dimensional. On the \(\|\cdot\|_\infty\)-unit sphere of \(Y\), tails tend uniformly to zero by compactness, hence the supremum norm is exactly the maximum over finitely many fixed coordinates. Similarly the map \(x\mapsto(d_nx_n)\) sends \(Y\) into a finite-dimensional subspace of \(c_0\); its supremum norm is again given by finitely many coordinates on that image. Both claims are trivial for the zero image; otherwise uniform tail bounds less than half the unit norm imply the assertion, and homogeneity extends it to all vectors. On \(L\) the norm is therefore a maximum of finitely many absolute-value linear forms and of sums of two such forms, equivalently a maximum of finitely many real linear functionals. The section \(B_X\cap L\) is a bounded intersection of finitely many halfspaces in finite dimension, hence a polytope. This is precisely real polyhedrality.

**Failure of uniformity.** Let \(e=(1,0)\). If it is the midpoint of two ball points, their scalar coordinates must both be 1 because each is at most 1; the ball condition then forces \(D(x)=0\) for each corresponding vector, hence \(x=0\), since every \(d_n>0\). Thus \(e\) is extreme. Set
\[
 a_n=(1-d_n,\mathbf e_n),
\]
where \(\mathbf e_n\) is the \(n\)-th coordinate vector. Then \(\|a_n\|=1\) and \(\|a_n-e\|=1\) for all \(n\).

Consider any exact antipode \(v=(s,y)\in B_X\) of \(e\). Since \(\|y\|_\infty\le1<2\), antipodality implies
\[
 |1-s|+D(y)=2,\quad |s|+D(y)\le1.
\]
The second inequality gives \(s\le1\), so the first implies \(s=D(y)-1\le0\). Therefore
\[
 \begin{aligned}
 \|a_n-v\|
 &\ge |1-d_n-s|+D(\mathbf e_n-y)\\
 &\ge 2-d_n-D(y)+D(y)-d_n\\
 &=2-2d_n.
 \end{aligned}
\]
This bound holds for every antipode. Consequently the distance from \(a_n\) to the antipode sphere of \(e\) tends to 2 despite \(\|a_n-e\|=1\). No positive UDSP modulus at \(\varepsilon=1\) exists.

Thus Problem 10.10 is completely refuted. This is a genuine nonvacuous failure at a single fixed extreme point, not just the absence of extreme points or a sequence of varying norms. Independent mathematical checking completed; external review and formalization pending.
