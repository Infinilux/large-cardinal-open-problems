# The sharp common UDSP modulus for complex matrix algebras (Problem 10.1)

Source: Peralta–Saavedra, [Double spheres, measures of eccentricity, partial isometries and tripotents](https://arxiv.org/pdf/2612.39683#page=61), Problem 10.1. We prove that the scalar modulus \(2-\sqrt{4-\varepsilon^2}\) works for all complex matrix algebras with the operator norm, without normality, and is optimal.

It suffices to show for every unitary \(u\in M_n(\mathbb C)\) (the extreme points of the ball) and every contraction \(A\),
\[
 \operatorname{dist}(A,\{v\in S_{M_n}:\|u-v\|=2\})\le\sqrt{4-\|u-A\|^2}.
\]
Multiplication by \(u^*\) reduces to \(u=I\). Put \(h=(A+A^*)/2\), and let \(c\) be its smallest eigenvalue, with unit eigenvector \(\xi\). Relative to \(\mathbb C\xi\oplus\xi^\perp\), the vanishing off-diagonal terms of \(h\) imply
\[
 A=\begin{pmatrix}\alpha&-b^*\\ b&B\end{pmatrix},\qquad \operatorname{Re}\alpha=c.
\]
Write \(\beta=\|b\|\), \(d=1-|\alpha|^2\ge\beta^2\) by contractivity, \(p=1+\alpha\), and \(L=2(1+c)=|p|^2+d\).

If \(d=0\), then \(b=0\), and \(v=(-1)\oplus B\) is a unit contraction in the antipode set with \(\|A-v\|=|p|=\sqrt L\).

Suppose \(d>0\), so \(p\ne0\). Put \(\mu=\bar p/p\), which has modulus one, and
\[
 \tau=\frac{\mu}{1-\mu\alpha}=\frac{\bar p}{d},
 \qquad D=B-\tau bb^*.
\]
The operator \(D\) is a contraction. For any \(x\in\xi^\perp\), define \(y=-\mu b^*x/(1-\mu\alpha)\). Direct substitution yields \(A(y,x)=(\mu^{-1}y,Dx)\). Contractivity of \(A\) and \(|\mu|=1\) give \(|y|^2+\|Dx\|^2\le |y|^2+\|x\|^2\).

Let \(v=(-1)\oplus D\). This is a unit contraction with \(\|I-v\|=2\). If \(b=0\), \(\|A-v\|=|p|\le\sqrt L\). Otherwise \(A-v\) vanishes on the orthogonal complement of \(\operatorname{span}\{\xi,b\}\) and preserves that subspace. In its orthonormal basis \(\xi,b/\beta\) the matrix is
\[
 T=\begin{pmatrix}p&-\beta\\ \beta&k\bar p\end{pmatrix},
 \qquad k=\beta^2/d\in[0,1].
\]
Compute
\[
 LI-T^*T=(1-k)\begin{pmatrix}
 d&\beta\bar p\\
 \beta p&d+(1+k)|p|^2
 \end{pmatrix}\succeq0.
\]
The inner Hermitian matrix has first diagonal entry \(d>0\) and determinant \(d^2+d(1+k)|p|^2-\beta^2|p|^2=d^2+d|p|^2>0\). Thus \(\|A-v\|\le\sqrt L\).

Finally contractivity gives \((I-A)^*(I-A)\le 2(I-h)\) in the operator order, so \(\|I-A\|^2\le2(1-c)\). Consequently
\[
 \|A-v\|\le\sqrt{2(1+c)}\le\sqrt{4-\|I-A\|^2}.
\]
This constructs an actual antipode for every contraction, including nonnormal matrices.

**Optimality.** Given \(0\le\varepsilon\le2\), choose a scalar \(a\) on the complex unit circle with \(|1-a|=\varepsilon\). Already in dimension one the only antipode of \(1\) is \(-1\), and \(|a+1|=\sqrt{4-\varepsilon^2}\). In fact \(A=aI\) has this exact distance to the antipode set in every finite dimension: any antipode \(v\) has a unit vector with \(v\xi=-\xi\) by norm attainment and equality in the Hilbert triangle inequality, so \(\|aI-v\|\ge|a+1|\), with equality at \(-I\). Thus the pointwise best common modulus is exactly
\[
 \boxed{\delta(\varepsilon)=2-\sqrt{4-\varepsilon^2}}.
\]
The argument is elementary and dimension independent. Independent mathematical checking completed; external review and formalization pending.
