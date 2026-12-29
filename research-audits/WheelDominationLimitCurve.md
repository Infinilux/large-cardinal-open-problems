# A non-multipartite limit curve of connected domination roots

**Scope.** The limit-curve question within [Shao–Zhao, Open Problem 4](https://arxiv.org/pdf/2609.06569v6#page=20) asks for a genuine limit curve for connected domination roots outside the complete multipartite setting. The wheels provide an example with the following exact set of finite accumulation points:
\[
\{0,-1\}\ \cup\ \{x\in\mathbb C:\operatorname{Re}x=-1/2\}.
\]
Here a limit is taken along wheel sizes tending to infinity. We do not claim to resolve the entire omnibus Open Problem 4.

## The wheel calculation

Let \(W_m=C_m\vee K_1\), with \(m\) rim vertices. For \(m\ge5\), \(C_m\) is not complete multipartite: the endpoints of a rim edge share a rim vertex nonadjacent to both, which is impossible in a complete multipartite graph. Thus neither is \(W_m\).

A connected dominating set with the hub may include any subset of the rim. Without the hub it is a connected dominating set of the cycle. A proper connected set of rim vertices is an interval, and it dominates the cycle exactly when it omits at most two vertices. For each of the two possible proper sizes there are \(m\) intervals. This gives the connected domination polynomial (the join identity for wheels also appears in Markus Dod (2015), [*Domination in graphs with application to network reliability*, Corollary 6.13](https://d-nb.info/1220912212/34#page=92))
\[
D_c(W_m,x)=x(1+x)^m+x^{m-2}\big[m(1+x)+x^2\big].
\]
For \(x\ne0\), put \(w=(1+x)/x\), so \(x=1/(w-1)\) and \(w\ne1\). The root equation becomes
\[
w^m+m w(w-1)^2+(w-1)=0.
\tag{1}
\]

Suppose roots converge to a finite \(x\ne0\) while \(m\to\infty\). Their transformed values tend to a finite \(w\ne1\). If \(|w|>1\), the exponential term of (1) outgrows the other terms along this sequence, which is impossible. If \(|w|<1\), divide by \(m\) and take the limit: \(w(w-1)^2=0\), so \(w=0\), giving \(x=-1\). This latter value does occur as a limit: the real left side of (1) is negative at \(w=0\) and positive at \(w=2/m\) for all sufficiently large \(m\). Zero itself is always a root of \(D_c\).

It remains to realize every \(w_0\) of modulus 1 other than \(1\). Take a small closed disk \(U\) centered at \(w_0\) with a slightly larger disk avoiding 0 and 1. The functions
\[
A_m(w)=-m w(w-1)^2-(w-1)
\]
are nonzero there for all sufficiently large \(m\), since \(A_m/m\) converges uniformly there to the nonvanishing function \(-w(w-1)^2\). Choose a holomorphic logarithm \(L_m\) of \(A_m\) whose imaginary part at \(w_0\) lies in \([-\pi,\pi]\). Uniformly on \(U\), we have \(L_m=\log m+O(1)\) and \(L_m'=O(1)\): the derivative is \(A_m'/A_m\), uniformly bounded, and the center value follows from the chosen branch and the nonzero limit of \(A_m(w_0)/m\).

Choose integers \(k_m\) with \(\exp(2\pi i k_m/m)\to w_0\) and put
\[
T_m(w)=\exp\big((L_m(w)+2\pi i k_m)/m\big).
\]
The maps converge uniformly to the constant \(w_0\) on \(U\), and their derivatives tend uniformly to zero. For all sufficiently large \(m\), \(T_m\) maps \(U\) into itself and is a contraction there, hence has a fixed point \(w_m\in U\). These fixed points satisfy \(w_m^m=A_m(w_m)\), so they solve (1), and \(w_m\to w_0\). Finally \(|(1+x)/x|=1\) is equivalent to \(\operatorname{Re}x=-1/2\). This proves the exact limit set. \(\square\)

## Supplement: a root bound in terms of vertex connectivity

For any connected graph \(G\) of order \(n\ge2\) and vertex connectivity \(\kappa\), each connected domination root \(z\) satisfies
\[
|z+1|< 4e\,n/\kappa .
\]
This uses vertex connectivity, rather than a claimed improvement depending solely on minimum degree.

Write \(D_c(G,x)=\sum_j c_j x^j\). For \(0\le j<\kappa\), deleting any \(j\) vertices leaves a connected graph, and every deleted vertex has a remaining neighbor because the minimum degree is at least \(\kappa\). Therefore \(c_{n-j}=\binom nj\) for \(j<\kappa\). The shifted polynomial has the form \(D_c(G,t-1)=t^n+\sum_{k=\kappa}^n a_{n-k}t^{n-k}\) because the coefficients of degrees greater than \(n-\kappa\) agree with those of \((1+(t-1))^n=t^n\). For each \(k\),
\[
|a_{n-k}|\le \sum_{j=0}^k \binom nj\binom{n-j}{k-j}=2^k\binom nk.
\]
If \(|t|\ge4en/\kappa\), the \(k\)-th term divided in modulus by \(|t|^n\) is at most \((2en/(k|t|))^k\le2^{-k}\), by the usual bound \(\binom nk\le(en/k)^k\). The finite sum for \(k\ge\kappa\ge1\) is strictly less than 1. Hence no root occurs there.
