# Universal net completions in arbitrary Archimedean ordered vector spaces (Problem 7.1)

Source: Cüneyt Çevik, [Nets in vector metric spaces](https://arxiv.org/pdf/2612.38015#page=12), Problem 7.1. We prove that the countable infimum property (CIP) is necessary for universal net completion even without a lattice, and hence give the exact characterization by (SOC), (SDP), (CIP) in the general Archimedean ordered setting.

Recall the source's definitions: a decreasing net \(a_\gamma\downarrow0\) in \(E\) has greatest lower bound zero; (CIP) means that each such net has a decreasing-to-zero sequence along increasing indices. A net completion is an isometric embedding into an o3-complete \(E\)-valued vector metric space with every point the d-o3-limit of a net from the original image. In d-o3 convergence, distances are eventually dominated by each member of some \(E_+\)-valued decreasing-to-zero net. The same domination condition on pairwise tail distances defines an o3-Cauchy net.

## Necessity of CIP without lattice operations

Suppose (CIP) fails, witnessed by \(a_\gamma\downarrow0\) on a directed set \(\Gamma\) such that no increasing sequence of indices has the same infimum zero. Every \(a_\gamma\) is nonzero, or else a constant sequence would work. Choose \(0\ne e\in E_+\) (one may take any \(a_\gamma\)). Form the set
\[
 X=\{(n,\gamma):n\in\mathbb N_{>0},\ \gamma\in\Gamma\}.
\]
Define its distances by a tree with formal row nodes \(q_n\) and a formal root: the edge from \((n,\gamma)\) to \(q_n\) has length \(n a_\gamma\), the edge from \(q_n\) to the root has length \(e/n\). Only the leaves are points of \(X\). Explicitly, the diagonal distance is zero, distinct leaves in row \(n\) have distance \(n(a_\gamma+a_\eta)\), and for \(m\ne n\),
\[
 d((n,\gamma),(m,\eta))= n a_\gamma+e/n+e/m + m a_\eta.
\]
The unique tree path has \(E_+\)-valued length obtained by summing its edges; symmetry and triangle inequality follow because the concatenation of two paths contains the direct path plus edges repeated with nonnegative lengths. Distinct leaves have nonzero distance (a sum of positive elements in a pointed cone cannot be zero if a summand is nonzero). Thus this is an \(E\)-valued vector metric; no lattice absolute value or disjointness is used.

Assume an o3-complete net completion \(Y\) exists, identifying \(X\) with its image. For each fixed \(n\), the row net \((n,\gamma)\) is o3-Cauchy: for both indices at least \(\gamma_0\) its distance is at most \(2n a_{\gamma_0}\), and these bounds decrease to zero. Let \(y_n\) be its limit in \(Y\).

The triangle inequality implies that when \(x_\lambda\to x\), a fixed-point distance \(d(x_\lambda,z)\) has d-o3 error bounded by the same decreasing-to-zero bounds as \(d(x_\lambda,x)\), in the sense of two-sided order inequalities. Such a two-sided order limit is unique: two limits differ by quantities bounded above and below by the sums of arbitrarily small decreasing bounds, whose infimum is zero (addition of two such nets preserves infimum zero on the product directed set). Applying this to the explicit tree formula gives
\[
 d((n,\gamma),y_m)=
 \begin{cases}
 n a_\gamma,&m=n,\\
 n a_\gamma+e/n+e/m,&m\ne n.
 \end{cases}
\]
For the same-row formula the exceptional term with index \(\gamma\) equal to the fixed leaf causes no issue, since the deviation from the displayed formula is always bounded in absolute order by \(n a_\eta\) for the varying index \(\eta\), whether or not it equals \(\gamma\). Taking a second row limit, \(d(y_n,y_m)=e/n+e/m\) when \(m\ne n\).

The sequence \(y_n\) is o3-Cauchy (the pairwise tail bound is \(2e/N\), which decreases to zero by Archimedeanness), so has a limit \(y\in Y\). Taking the limit of the preceding fixed-leaf distance formula as \(m\to\infty\) gives
\[
 d((n,\gamma),y)=n a_\gamma+e/n.
\]
By net-density there is a net \(x_\lambda=(n_\lambda,\gamma_\lambda)\in X\) converging to \(y\), with distances dominated by a decreasing-to-zero net \(b_\delta\). Fix one \(\delta_0\) and restrict to a tail where
\[
 n_\lambda a_{\gamma_\lambda}+e/n_\lambda\le b_{\delta_0}=:b.
\]
The integers \(n_\lambda\) are unbounded on this tail. Otherwise, if bounded by \(N\), then \(e/N\le d(x_\lambda,y)\) there. For every \(\delta\) choose an index beyond both that tail and the tail with distance at most \(b_\delta\). This would make \(e/N\) a nonzero positive lower bound for \(b_\delta\downarrow0\), impossible.

For each \(j\ge1\) choose an index in the fixed tail with \(n_{\lambda_j}\ge j\). Then \(j a_{\gamma_{\lambda_j}}\le b\). Recursively choose increasing indices \(\gamma'_j\) in \(\Gamma\) dominating the chosen \(\gamma_{\lambda_j}\) and the previous \(\gamma'_{j-1}\). Monotonicity yields \(j a_{\gamma'_j}\le b\). If \(w\) is any lower bound of this decreasing sequence, then
\[
 j w\le j a_{\gamma'_j}\le b \quad(j=1,2,\ldots).
\]
Archimedeanness forces \(w\le0\). Since zero is a lower bound, \(a_{\gamma'_j}\downarrow0\), contradicting failure of (CIP). Hence the indicated vector metric space has no net completion. This proves necessity.

## Full characterization

For \(E\ne0\), if every \(E\)-valued vector metric space has a net completion, the proof above gives (CIP). By Lemma 6.4(i),(iii) of the source, each such net completion is then a sequential completion. The earlier paper by the same author, [Completions of vector metric spaces and the diagonal property of order convergence](https://arxiv.org/html/2611.12365v1#S4), Theorem 4.8, states for arbitrary nonzero Archimedean ordered vector spaces (not just lattices) that universal sequential completion is equivalent to (SOC) and (SDP). Thus both properties are necessary as well. Conversely the sufficiency of (SOC), (SDP) and (CIP) is precisely Theorem 6.5 of the source, including uniqueness and agreement with the sequential completion.

For \(E=0\), the only nonempty vector metric space has one point; all three properties are trivial. Therefore for every Archimedean ordered vector space,
\[
 \boxed{\text{Universal net completion}\ \Longleftrightarrow\
 \text{(SOC)}+\text{(SDP)}+\text{(CIP)}.}
\]
No lattice assumption is hidden in the proof. The core new step is the row-root metric with countably many levels rather than a lattice family of disjoint positive elements. Independent mathematical checking completed; external review pending.
