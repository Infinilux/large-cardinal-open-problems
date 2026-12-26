# Trace class has a dimension-independent UDSP modulus (Problem 10.11, partial)

Source: Peralta–Saavedra, [Double spheres, measures of eccentricity, partial isometries and tripotents](https://arxiv.org/pdf/2612.39683#page=62), Problem 10.11. We prove that the real and complex trace class \(C_1(H)\) have UDSP with a common positive modulus independent of Hilbert dimension:
\[
 \delta(\varepsilon)=\varepsilon^4/3136 \qquad(0<\varepsilon\le2).
\]
We also disprove the real \(L^1\) modulus \(\delta(\varepsilon)=\varepsilon\) from source Proposition 9.13 for real trace class. The question of using the precise complex modulus from that proposition is not settled by this proof.

## 1. Dimension-independent modulus

The extreme points of the trace-class unit ball are the unit rank-one operators \(xy^*\) for unit \(x,y\). This follows from singular-value decomposition: a rank greater than one permits a nontrivial perturbation of positive singular values at fixed sum; norming by \(xy^*\) and equality in the Hilbert scalar products show the norm-one rank-one operators are extreme. Left and right multiplication by Hilbert-space unitaries (orthogonal operators in the real case) reduce any such extreme point to the rank-one projection \(P\) onto a fixed unit vector \(\xi\). Write \(Q=I-P\).

For \(A\in B_{C_1(H)}\), write, relative to \(\mathbb K\xi\oplus\xi^\perp\),
\[
 A=\begin{pmatrix}\alpha & \mathrm{row}\\ \mathrm{col}&D\end{pmatrix},
 \quad t=\|D\|_1,\quad r=1-t,\qquad
 v=\begin{pmatrix}-r&0\\0&D\end{pmatrix}.
\]
Then \(r\ge0\), \(\|v\|_1=1\), \(\|P-v\|_1=2\). Thus \(v\) is a genuine antipode. Set \(\eta=2-\|A-v\|_1\).

Take a singular-value expansion \(A=\sum_i\lambda_i x_i y_i^*\) with unit vectors and total weight at most 1 (trace-class operators have at most countably many nonzero singular values, also on nonseparable Hilbert space). Put \(p=\sum_i\lambda_i\|Px_i\|^2,\ q=\sum_i\lambda_i\|Py_i\|^2\). Cauchy–Schwarz gives
\[
 t=\|QAQ\|_1
 \le\sum_i\lambda_i\|Qx_i\|\|Qy_i\|
 \le\sqrt{(1-p)(1-q)}.
\]
In particular \(p,q\le1-t^2\le2r\); also \(\|PA\|_1\le\sqrt p\) and \(\|QAP\|_1\le\sqrt q\) by the same expansion and Cauchy–Schwarz. Hence if \(r\le1/8\),
\[
 \|A-v\|_1\le\|A-QAQ\|_1+r\le2\sqrt{2r}+r\le9/8,
\]
so \(\eta\ge7/8\), much stronger than required.

Now assume \(r>1/8\). Choose a bounded contraction \(T\) norming \(A-v\), so \(\operatorname{Re}\operatorname{tr}(T^*(A-v))=2-\eta\) (polar decomposition, or trace/operator norm duality). As both \(A,v\) have norm at most 1,
\[
 \operatorname{Re}\operatorname{tr}(T^*A)\ge1-\eta,\qquad
 \operatorname{Re}\operatorname{tr}(T^*v)\le-1+\eta .
\]
The latter and the block form of \(v\) imply
\[
 r(1-\operatorname{Re}T_{00})+
 t+\operatorname{Re}\operatorname{tr}(T_{QQ}^*D)\le\eta .
\]
Both summands are nonnegative. In particular \(1-\operatorname{Re}T_{00}\le8\eta\). Contractivity gives
\[
 |1-T_{00}|\le4\sqrt\eta,\qquad
 \|PTQ\|,\ \|QTP\|\le4\sqrt\eta
\]
via \(1-|T_{00}|^2\le2(1-\operatorname{Re}T_{00})\). The scalar, row and column components of \(A\) each have trace norm at most 1 (compression with orthogonal projections is contractive in trace norm). Therefore
\[
 1-\eta\le\operatorname{Re}\operatorname{tr}(T^*A)
 \le\operatorname{Re}\alpha+12\sqrt\eta-t+\eta,
\]
and for \(\eta\le1\) this implies \(1-\operatorname{Re}\alpha\le14\sqrt\eta\).

We finally bound the distance from \(P\) by the scalar coordinate. For unit vectors \(x,y\), put \(\alpha_{x,y}=\langle \xi,xy^*\xi\rangle\) with the convention identifying this as the \((0,0)\) scalar entry. A direct rank-two trace norm identity gives
\[
 \|xy^*-P\|_1^2=
 2-2\operatorname{Re}\alpha_{x,y}
 +2\sqrt{(1-|\langle x,\xi\rangle|^2)(1-|\langle y,\xi\rangle|^2)}
 \le4(1-\operatorname{Re}\alpha_{x,y}).
\]
For the identity, the sum of squares of the at most two singular values is the displayed first two terms from the Hilbert-Schmidt norm, and their product is the square root term, obtained by the two-dimensional determinant in bases of the output span \(\{x,\xi\}\) and input span \(\{y,\xi\}\). Degenerate spans are included by continuity. The inequality follows from Cauchy–Schwarz in \(\mathbb R^2\), namely \(ab+\sqrt{(1-a^2)(1-b^2)}\le1\) for \(a,b\in[0,1]\), and \(\operatorname{Re}\alpha_{x,y}\le ab\).

Apply the triangle inequality and scalar Jensen to the singular expansion of \(A\) above, adding the zero operator with weight \(1-\sum_i\lambda_i\) (whose squared distance to \(P\) is 1, at most 4). This gives
\[
 \|A-P\|_1^2\le4(1-\operatorname{Re}\alpha)\le56\sqrt\eta.
\]
Thus \(\|A-P\|_1\ge\varepsilon\) implies \(\eta\ge\varepsilon^4/3136\). The cases \(r\le1/8\) or \(\eta>1\) satisfy this too, since \(\varepsilon\le2\). We have exhibited an antipode \(v\) with distance at most \(2-\varepsilon^4/3136\), uniformly over all real or complex Hilbert dimensions.

## 2. The real linear modulus is false, already in dimension two

Let \(H=\mathbb R^2\), \(P=\xi\xi^*\), and \(A=xx^*\) for \(x=c\xi+s\zeta\), with \(\xi,\zeta\) orthonormal, \(0<s<1\), \(c=\sqrt{1-s^2}\). Then \(\|A-P\|_1=2s\). For any antipode \(v\) of \(P\), choose a real operator contraction \(T\) norming \(P-v\). Equality in the norming sum forces \(\operatorname{tr}(T^*P)=1\), \(\operatorname{tr}(T^*v)=-1\), so \(T\xi=T^*\xi=\xi\) by Hilbert-space equality. Therefore
\[
 \|A-v\|_1\ge\operatorname{tr}(T^*(A-v))
   =\langle T^*x,x\rangle+1
   \ge1+c^2-s^2=2-2s^2>2-2s.
\]
This contradicts the linear real modulus of Proposition 9.13 at \(\varepsilon=2s\). The same lower bound holds for complex trace class, but does not by itself rule out its smaller square-root modulus.

A quantitative refinement in the real plane gives the exact antipode distance \(2c\). Indeed the norming operator above is of the form \(T=\operatorname{diag}(1,\tau)\) with \(\tau\in[-1,1]\). If \(|\tau|<1\), equality in the singular-vector trace bound for \(-v\) forces all singular vectors into the \(\xi\)-line (each must belong to the isometric subspace of \(T\)), so \(v=-P\), of distance 2 from \(A\). If \(\tau=1\), then \(-v\) is positive semidefinite of trace 1 by the same trace equality, and the distance is 2. If \(\tau=-1\), write \(J=-T=\operatorname{diag}(-1,1)\); trace equality forces \(v=JR\) for some positive semidefinite \(R\) of trace 1, since \(Jv\) has trace equal to its norm 1. Multiplying by \(J\) reduces the distance to \(\|JA-R\|_1\). Its trace is \(-2c^2\) and its off-diagonal skew difference is \(-2cs\), independent of symmetric \(R\). The operator norm-one real rotations used as trace-dual tests give
\[
 \|JA-R\|_1\ge\sqrt{\operatorname{tr}(JA-R)^2+
 ((JA-R)_{12}-(JA-R)_{21})^2}=2c .
\]
This is attained by \(v=I-P\), an antipode with \(\|A-v\|_1=2c\). Thus the scalar square-root modulus is also an upper limit on any optimal real trace-class modulus.

The existence question is fully answered affirmatively, and the real proposed modulus is fully answered negatively. The exact complex modulus from Proposition 9.13 is still open here, so we label the whole numbered question partial until this is settled. Independent mathematical checking completed; external review pending.
