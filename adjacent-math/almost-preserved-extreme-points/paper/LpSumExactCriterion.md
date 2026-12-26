# Exact APEP criterion in ℓp-sums, including interior points (Question 8.2)

Source: Aliaga–García-Lirola–Guerrero-Viu–Raja–Rueda Zoca, [Almost preserved extreme points](https://arxiv.org/pdf/2510.21234#page=37), Question 8.2. We give a necessary-and-sufficient condition for every point of the ball of an arbitrary \(\ell_p\)-sum, \(1<p<\infty\), including the interior case asked in the question. It strengthens the sufficient condition in the source Proposition 8.3.

Discard zero summands; write \(X=(\bigoplus_{i\in I}X_i)_p\) and \(A_i=\operatorname{ape}(B_{X_i})\). For \(x=(x_i)\in B_X\) define
\[
 R_i(x_i)=\{r\in(0,1]:\,x_i/r\in A_i\}
       \ \cup\ \bigl(\{0\}\text{ if }x_i=0,\ \varnothing\text{ otherwise}\bigr).
\]
Then
\[
 \boxed{x\in\operatorname{ape}(B_X)\iff
 \exists r_i\in R_i(x_i):\
 \begin{cases}
 \sum_i r_i^p=1,& I\text{ finite},\\
 \sum_i r_i^p\le1,& I\text{ infinite}.
 \end{cases}}
 \tag{1}
\]
The zero space itself can be treated separately according to the convention about slices of its singleton ball; the theorem is for at least one nonzero summand.

We use source Theorem 3.9,
\[
 x\in\operatorname{ape}(B_X)
 \quad\Longleftrightarrow\quad
 x\in\overline{\operatorname{ext}(B_{X^{**}})}^{\,w^*},
\]
and the standard isometric identifications \(X^*=(\bigoplus_iX_i^*)_q\) for \(1/p+1/q=1\), \(X^{**}=(\bigoplus_iX_i^{**})_p\). The extreme-point description in source (4.2) says that the extreme points of \(B_{X^{**}}\) are precisely the norm-one vectors whose every nonzero coordinate, normalized by its own norm, is extreme in its summand bidual ball.

**Necessity.** Suppose \(x\) is in the weak* closure of those extreme points. Take a net \(z_\alpha\in\operatorname{ext}(B_{X^{**}})\) weak* converging to \(x\). By compactness of the product \([0,1]^I\), pass to a subnet for which each \(\|z_{\alpha,i}\|\) converges to \(r_i\in[0,1]\). Every finite partial sum of their \(p\)-th powers is at most one; hence \(\sum_i r_i^p\le1\), with equality for finite \(I\). If \(r_i=0\), weak* convergence by coordinate tests forces \(x_i=0\). If \(r_i>0\), eventually \(z_{\alpha,i}\ne0\), and the normalized coordinates \(z_{\alpha,i}/\|z_{\alpha,i}\|\) are extreme in the summand bidual ball and converge weak* to \(x_i/r_i\). Apply Theorem 3.9 in \(X_i\) to conclude \(x_i/r_i\in A_i\). So every \(r_i\) is admissible.

**Sufficiency.** Suppose such radii exist. Consider any basic weak* neighborhood of \(x\) in \(X^{**}\), specified by finitely many functionals \(f^1,\ldots,f^m\in X^*\) and a positive tolerance. If \(I\) is infinite, choose a finite subset \(F\subset I\) so that all the \(\ell_q\)-norms of the tails of \(f^j\) off \(F\) are as small as desired. If \(I\) is finite take \(F=I\). For every \(i\in F\) with \(r_i>0\), the summand's APEP property provides an extreme \(e_i\in B_{X_i^{**}}\) approximating \(x_i/r_i\) on these finitely many coordinate weak* tests to arbitrary accuracy. Set \(z_i=r_i e_i\) on those coordinates, and \(z_i=0\) if \(r_i=0\). In the finite case the squared-\(p\) norm sum is 1 by assumption. In the infinite case choose any \(j_0\in I\setminus F\), and an extreme point of the ball of \(X_{j_0}^{**}\) (there exists one by weak* compactness and Krein–Milman). Set \(z_{j_0}\) equal to this unit extreme vector times
\[
 (1-\sum_{i\in F}r_i^p)^{1/p},
\]
and make all other coordinates zero. In either case \(z\) is extreme in \(B_{X^{**}}\) by the stated description. Errors in the finite coordinates can be chosen arbitrarily small, and each functional's error from the tail is bounded by \(2\|f^j|_{I\setminus F}\|_q\) by Hölder's inequality, since \(x,z\) both lie in the ball. Thus \(z\) can be chosen in the given neighborhood. Theorem 3.9 now yields the sufficiency.

For infinite \(I\), (1) can be written without the existential radii: set \(m_i(x_i)=\inf R_i(x_i)\) with value \(+\infty\) for an empty set. If \(x_i\ne0\), any admissible radius is at least \(\|x_i\|>0\), and \(A_i\) is norm closed by Theorem 3.9, so any finite infimum is attained. For zero coordinates the minimum is 0. Therefore
\[
 x\in\operatorname{ape}(B_X)
 \quad\Longleftrightarrow\quad
 \sum_{i\in I} m_i(x_i)^p\le1
 \quad (I\ \text{infinite}).
\]
This completes the requested interior classification in terms of the APEP sets of the summands. It also agrees with the known sphere case: if \(\|x\|=1\), every admissible radius is at least the coordinate norm, so the sum constraint forces every radius to equal it. Independent mathematical checking completed; external review pending.
