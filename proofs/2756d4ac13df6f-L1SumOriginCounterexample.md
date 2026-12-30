# Zero can be an APEP of an ℓ1-sum with no such summand (Question 8.1)

Source: Aliaga–García-Lirola–Guerrero-Viu–Raja–Rueda Zoca, [Almost preserved extreme points](https://arxiv.org/pdf/2510.21234#page=37), Question 8.1. The answer is **negative**, even for a countable sum of finite-dimensional Hilbert spaces.

Recall that \(x\in C\), for a bounded closed convex set \(C\), is an almost preserved extreme point (APEP) if every relatively weakly open neighborhood of \(x\) contains a nonempty slice of \(C\). Take \(X_i=\mathbb R^i\) with the Euclidean norm and \(X=(\bigoplus_{i\ge1}X_i)_1\).

No \(0\in B_{X_i}\) is APEP. In finite dimension the weak and norm topologies agree; the relatively open ball of radius \(1/2\) about zero contains no nonempty slice of the unit ball, since every norm-one linear functional attains its positive maximum at a unit vector, and this point belongs to every nonempty upper slice defined by that functional.

In contrast \(0\) is an APEP of \(B_X\). Let \(W\) be a relatively weakly open neighborhood of zero. It contains a basic neighborhood specified by finitely many bounded linear functionals \(f_1,\ldots,f_m\in X^*\) and positive tolerances. Select \(i>m\). There is a unit vector \(e\in X_i\) annihilated by all the restrictions \(f_j|_{X_i}\) (dimension counting). Denote its coordinate embedding into \(X\) by \(\widehat e\in S_X\). Then \(\widehat e\) belongs to that basic neighborhood, with all test values zero.

In fact \(\widehat e\) is strongly exposed by the norm-one functional \(h(z)=\langle z_i,e\rangle\). For any \(\delta>0\) and \(z\in B_X\) with \(h(z)>1-\delta\), we have
\[
 \sum_{j\ne i}\|z_j\|<\delta,\qquad
 \|z_i-e\|_2^2=\|z_i\|_2^2+1-2\langle z_i,e\rangle<2\delta .
\]
Thus \(\|z-\widehat e\|_X<\sqrt{2\delta}+\delta\). Taking \(\delta>0\) sufficiently small ensures the entire nonempty slice \(\{z\in B_X:h(z)>1-\delta\}\) lies in \(W\), since all finitely many \(f_j\) vanish at \(\widehat e\) and are norm continuous. This is exactly the APEP condition at zero.

Thus \(0\) is an APEP of the \(\ell_1\)-sum but of none of its summands, answering Question 8.1. The same example works over the complex field by using real parts of the functionals and sufficiently high complex dimension. Independent mathematical checking completed; external review pending.


## Exact uniform local criterion for arbitrary ℓ1-sums

In fact there is a necessary and sufficient condition at zero that explains the mechanism. Discard any zero summands. For positive integer \(m\) and real \(\varepsilon>0\), say a summand \(X_i\) has property \(P_i(m,\varepsilon)\) if for **every** \(m\)-tuple \(f_i^1,\ldots,f_i^m\in B_{X_i^*}\) there is a nonempty slice \(S_i\) of \(B_{X_i}\) entirely contained in
\[
 \{z: |f_i^j(z)|<\varepsilon,\ j=1,\ldots,m\}.
\]
Then
\[
 0\in\operatorname{ape}(B_X)
 \quad\Longleftrightarrow\quad
 \forall m,\varepsilon>0\ \exists i:\ P_i(m,\varepsilon).
\]
For necessity, if some \(m,\varepsilon\) fails in every summand, choose one local witnessing tuple for each. Assemble them into \(m\) global functionals \(f^j=(f_i^j)_i\in B_{X^*}\), using \(X^*=(\bigoplus_iX_i^*)_\infty\). The APEP condition gives a nonempty slice of \(B_X\) inside their strips about zero. Write the slice as \(\operatorname{Re}g(z)>1-\alpha\) with \(\|g\|=1\). Some coordinate has \(\|g_i\|>1-\alpha\), so the restriction of the slice to that coordinate alone is a nonempty slice of \(B_{X_i}\) contained in all the witnessing local strips, a contradiction.

Conversely, take a global tuple of norm at most one and a positive target tolerance \(\varepsilon\). Choose \(i\) satisfying \(P_i(m,\varepsilon/2)\), and a local slice contained in its \(m\) strips. Normalize its defining functional \(g_i\) to norm one, and shrink the slice parameter to \(\alpha\le\varepsilon/2\). Extend \(g_i\) by zero on other summands, giving a global slice. Every \(z\) in that global slice has \(z_i\) in the local slice and \(\sum_{j\ne i}\|z_j\|<\alpha\); hence each global test value has absolute value less than \(\varepsilon/2+\alpha\le\varepsilon\). Scaling and choosing a common tolerance handles any basic weak neighborhood of zero. This proves sufficiency. The key distinction from existence of one APEP summand is the order of quantifiers: the summand may depend on the number and tolerance of tests.
