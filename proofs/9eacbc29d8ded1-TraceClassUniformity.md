# The sharp common UDSP modulus of trace class (Problem 10.11)

Source: Peralta–Saavedra, [Double spheres, measures of eccentricity, partial isometries and tripotents](https://arxiv.org/pdf/2612.39683#page=62), Problem 10.11. The question is completely answered. Every real or complex trace class \(C_1(H)\) has UDSP, with common modulus
\[
 \boxed{\delta(\varepsilon)=2-\sqrt{4-\varepsilon^2}},\qquad 0<\varepsilon\le2 ,
\]
independent of the Hilbert dimension and valid also in infinite dimension. In the complex case this is exactly the proposed modulus of Proposition 9.13, optimally. The real \(L^1\) linear modulus \(\delta(\varepsilon)=\varepsilon\) from the same proposition is false for real trace class, already in dimension two. The square-root modulus is optimal over real Hilbert spaces of dimension at least two. We construct actual antipodes, not just an infimum estimate.

## 1. A trace-norm rank-one subtraction bound

The extreme points of the trace-class unit ball are the unit rank-one operators \(xy^*\) for unit \(x,y\). This follows from singular-value decomposition: a rank greater than one permits a nontrivial perturbation of positive singular values at fixed sum; norming by \(xy^*\) and equality in the Hilbert scalar products show the norm-one rank-one operators are extreme. Left and right multiplication by Hilbert-space unitaries (orthogonal operators in the real case) reduce any such extreme point to the rank-one projection \(P\) onto a unit vector \(\xi\). Put \(Q=I-P\).

Given \(A\in B_{C_1(H)}\), write \(s=\|A\|_1,\ \alpha=A_{00}\) for the scalar entry on \(\xi\), \(D=QAQ\) on \(QH\), and \(t=\|D\|_1\). We claim
\[
 \|A-P\|_1^2\le s^2+1-2\operatorname{Re}\alpha+2t
             \le 2(1-\operatorname{Re}\alpha+t).
 \tag{1}
\]
For any trace-class \(B\), its singular values \(\lambda_i\), at most countably many nonzero even if \(H\) is nonseparable, show that \(\bigwedge^2B\) is trace class on the antisymmetric Hilbert space with nonzero singular values \(\lambda_i\lambda_j,\ i<j\). Consequently
\[
 \|B\|_1^2=\|B\|_2^2+2\|\bigwedge^2B\|_1 ,
\]
where the 2-norm is Hilbert–Schmidt. For \(A-P\) its squared Hilbert–Schmidt norm is \(\|A\|_2^2+1-2\operatorname{Re}\alpha\). The difference \(\bigwedge^2(A-P)-\bigwedge^2 A\) vanishes on \(\bigwedge^2 QH\); on \(\xi\wedge x\), \(x\in QH\), it equals \(-\xi\wedge D x\). Thus its trace norm is \(t\), so the triangle inequality for the exterior-square norm gives (1).

## 2. Explicit antipode construction in every dimension

Choose a negative polar extension \(U\) for \(D\) on \(QH\), which is an isometry or a coisometry. More precisely the polar partial isometry of \(D\) is a unitary from its initial support to its final support. The two orthogonal defect spaces have comparable Hilbert dimensions; extend on the smaller defect space isometrically into the larger, or use the adjoint construction if the reverse inequality holds. This yields an isometric or coisometric extension of the polar part; take its negative for \(U\). The zero-dimensional or zero-operator cases are immediate. Define \(T=P\oplus U\). It is an isometry or a coisometry on \(H\), with \(T\xi=T^*\xi=\xi\), and
\[
 k=\operatorname{Re}\operatorname{tr}(T^* A)=\operatorname{Re}\alpha-t .
\]
The last equality is exact because \(U\) agrees with the negative polar part on the support of \(D\).

First suppose \(T\) is an isometry. Let \(A=V|A|\) be its polar decomposition and put
\[
 v=-T\bigl(|A|+(1-s)P\bigr).
\]
As \(T^*T=I\), multiplication by \(T\) preserves trace norm, so \(\|v\|_1=1\), and
\[
 \operatorname{Re}\operatorname{tr}(T^*v)=-1,\qquad
 \operatorname{Re}\operatorname{tr}(T^*P)=1 .
\]
Duality yields \(\|P-v\|_1=2\); this is an actual antipode. Also
\[
 A-v=(V+T)|A|+(1-s)P.
\]
Factor the first summand as \((V+T)|A|^{1/2}\cdot |A|^{1/2}\). The Hilbert–Schmidt Cauchy–Schwarz (Schatten Hölder) inequality gives
\[
 \|(V+T)|A|\|_1
 \le\sqrt{s\operatorname{tr}(|A|(V+T)^*(V+T))}
 =\sqrt{2s(s+k)}.
\]
Here \(V^*V\) is the identity on the support of \(|A|\), \(T^*T=I\), and the real cross trace is \(k\). Therefore by ordinary Cauchy–Schwarz in \(\mathbb R^2\),
\[
 \|A-v\|_1
 \le\sqrt{2s(s+k)}+1-s
 \le\sqrt{(s+1-s)(2(s+k)+1-s)}
 =\sqrt{1+s+2k}\le\sqrt{2(1+k)}.
 \tag{2}
\]
The radicands are nonnegative since \(|k|\le s\le1\). The case \(s=0\) also follows directly.

If \(T\) is a coisometry, apply the preceding construction to \(A^*,T^*\) and take the adjoint of the resulting antipode, equivalently \(v=-(|A^*|+(1-s)P)T\). All distances are invariant under taking adjoints, and the real trace pairing \(k\) is unchanged.

Combining (1),(2) gives
\[
 \|A-v\|_1\le \sqrt{2(1+k)}
       \le\sqrt{4-\|A-P\|_1^2}.
\]
If \(\|A-P\|_1\ge\varepsilon\), this proves the claimed modulus. The use of isometric or coisometric extensions rather than a unitary extension is crucial for arbitrary infinite-dimensional trace class, where the polar defects can have different dimensions.

## 3. Optimality and the failure of the real linear modulus

In complex dimension one take \(A=a\in\mathbb C\) with \(|a|=1\), \(|a-1|=\varepsilon\). The only antipode of 1 is \(-1\), and \(|a+1|=\sqrt{4-\varepsilon^2}\). Thus no stronger common complex modulus is possible.

For real \(H=\mathbb R^2\), let \(P=\xi\xi^*\), \(A=xx^*\) with \(x=c\xi+s_0\zeta\), where \(\xi,\zeta\) are orthonormal, \(0<s_0<1\), \(c=\sqrt{1-s_0^2}\). Then \(\|A-P\|_1=2s_0\). For any antipode \(v\) of \(P\), choose a real operator contraction \(T_0\) norming \(P-v\). Equality forces \(\operatorname{tr}(T_0^*P)=1\), \(\operatorname{tr}(T_0^*v)=-1\), hence \(T_0\xi=T_0^*\xi=\xi\) and \(T_0=\operatorname{diag}(1,\tau)\), \(\tau\in[-1,1]\). Already the bound
\[
 \|A-v\|_1\ge \operatorname{tr}(T_0^*(A-v))
 \ge1+c^2-s_0^2=2-2s_0^2>2-2s_0
\]
refutes the proposed real linear modulus.

For the exact distance, if \(|\tau|<1\), equality in the singular-vector duality bound for \(-v\) forces all its right and left singular vectors into the \(\xi\)-line (the unique isometric subspace of \(T_0\)), and \(v=-P\), giving distance 2. If \(\tau=1\), \(-v\) is positive semidefinite of trace 1 by trace equality, yielding distance 2. If \(\tau=-1\), write \(J=-T_0=\operatorname{diag}(-1,1)\); trace equality forces \(v=JR\) for a real positive semidefinite matrix \(R\) of trace 1 (since \(Jv\) has trace equal to its norm 1). Then \(\|A-v\|_1=\|JA-R\|_1\). This matrix has trace \(-2c^2\) and skew off-diagonal difference \(-2cs_0\), independent of symmetric \(R\). Testing against the norm-one real rotations in the trace dual gives
\[
 \|JA-R\|_1\ge
 \sqrt{\operatorname{tr}(JA-R)^2+((JA-R)_{12}-(JA-R)_{21})^2}
 =2c .
\]
The antipode \(v=I-P\) in this plane realizes distance \(2c\). So for every \(0<\varepsilon<2\) in real dimension two the best possible modulus is no larger than \(2-\sqrt{4-\varepsilon^2}\), with endpoints obtained directly or by continuity. This proves optimality of the common real modulus (real dimension one alone has the better linear modulus).

Hence Problem 10.11 is answered affirmatively for existence and the proposed complex modulus, negatively for the proposed real linear modulus, and the common replacement is optimal. Independent mathematical checking completed; external review and formalization pending.
