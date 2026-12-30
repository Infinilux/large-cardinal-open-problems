# Strict log-concavity beyond the real-rooted pendant range

**Question and scope.** Lale Baylar, [*Real-Rootedness via Pendant Extensions and Clique Graphs*, §7, third further question](https://arxiv.org/pdf/2612.40931v1#page=17), asks which special cases retain log-concavity or unimodality when three or more pendant hyperedges are attached at every vertex. Theorem 3.5 there shows that equal-size attachments in this range destroy real-rootedness for every nonconstant real-rooted input. We give an affirmative answer for **every** base in the bounded-edge-size, vertex-degree-at-most-two linear class, with no restriction on the number of pendant edges. In particular this covers every length and uniformity of the hyperpaths in §4 of that paper. We do not settle arbitrary linear hypertrees, or the distinct question about partially attaching teeth to Galvin–Sharpe hypercombs.

## Theorem

Let $H$ be a finite linear hypergraph: distinct hyperedges share at most one vertex. Suppose each hyperedge has at most $\ell$ vertices, with $\ell\ge2$, and each vertex belongs to at most two hyperedges. Choose integers $b\ge3$ and $a_1,\dots,a_b\ge\ell-1$. At **each** old vertex $v$, adjoin $b$ edges, the $j$th consisting of $v$ plus $a_j$ new vertices. The new vertices are private to their edges; the list of sizes is the same at every old vertex. Write $s_k$ for the number of $k$-element sets meeting every edge of the extension in at most one vertex. Then
\[
s_k^2>s_{k-1}s_{k+1}
\]
at every interior index of the coefficient support. In particular $(s_k)$ is unimodal. Taking every $a_j=\ell-1$ gives ordinary $\ell$-uniform attachments to any $\ell$-uniform linear hyperpath.

### 1. The old polynomial is a matching generating function with bounded reciprocal roots

Form an ordinary graph $J$ with one vertex for each old hyperedge. Each old vertex belonging to two hyperedges becomes an edge of $J$ joining their representatives. For an old vertex belonging to one edge, join that representative to a fresh leaf. For each isolated old vertex add a separate copy of $K_2$. Linearity makes $J$ simple. Its maximum degree is at most $\ell$.

There is a bijection from the vertices of $H$ to the edges of $J$. Two distinct old vertices share a hyperedge exactly when their associated graph edges share an endpoint. Thus the old strong independence polynomial is the matching enumerator $M(z)=\sum_{i=0}^r m_i(J)z^i$. Write $q=|V(J)|$. The classical matching polynomial is $t^q M(-1/t^2)$. By the [Heilmann–Lieb root bound, in the normalization of Marcus–Spielman–Srivastava, Theorems 3.1–3.2, citing Heilmann–Lieb 4.2–4.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v182-n1-p07-p.pdf#page=6), its nonzero roots come in real opposite pairs, of absolute value at most $2\sqrt{\ell-1}$. For maximum degree zero or one this bound also follows directly from the disjoint single edges and isolated vertices. By pairing roots (or substituting in the displayed polynomial) we obtain
\[
M(z)=\prod_{i=1}^r(1+\lambda_i z),\qquad 0<\lambda_i\le4(\ell-1).
\]

### 2. Adding a linear term to a product

Let $B(z)=\prod_{j=1}^b(1+a_jz)=\sum_{k=0}^b e_k z^k$ and $a=\min_j a_j$. We claim that $B(z)+\lambda z$ has strictly log-concave coefficients whenever $0\le\lambda<5a$.

For $\lambda=1$, the exceptional-index Newton argument already appears in [Galvin–Sharpe, §2.1, proof for a hyperstar](https://academicweb.nd.edu/~dgalvin1/pdf/journal/linear-hyperpaths_J.pdf#page=10). We need the bound for an entire interval of $\lambda$ to accommodate all matching roots. The positive coefficients $e_k$ are strictly log-concave at every interior index by Newton's normalized inequalities. Raising $e_1$ helps the inequality at index one, leaves every index $k\ge3$ unchanged, and can hurt only the index-two inequality. Its exact threshold is $\lambda<e_2^2/e_3-e_1$. By Newton at index two,
\[
\frac{e_2^2}{e_3}-e_1
\ \ge\ \left(\frac{\binom b2^2}{\binom b1\binom b3}-1\right)e_1
=\frac{b+1}{2(b-2)}\,e_1
\ \ge\frac{b(b+1)}{2(b-2)}a\ \ge 5a.
\]
Indeed the last inequality is $(b-4)(b-5)\ge0$ for integral $b\ge3$. This proves the claim. The constant five is sharp **for this factor bound**: at $b=4$ or $5$ and $a_j=a$, the index-two inequality becomes equality for $\lambda=5a$.

### 3. Putting the factors together

Conditional on a strong independent set $S$ of old vertices, the pendant choices have polynomial $B(z)^{n-|S|}$, where $n=|V(H)|$. Each vertex in $S$ forbids its own pendants, and at every other vertex each pendant edge supplies either no vertex or one of its auxiliary vertices. Hence the polynomial of the whole extension is
\[
 B(z)^n M\bigl(z/B(z)\bigr)=B(z)^{n-r}\prod_{i=1}^r\bigl(B(z)+\lambda_i z\bigr).
\]
This is the common-list version of Baylar's Theorem 3.2; the substitution itself is not claimed as new. Since $\lambda_i\le4(\ell-1)\le4a<5a$, every displayed factor is positive on its whole coefficient support and strictly log-concave.

For completeness, strict log-concavity is preserved under these products. Extend any such coefficient sequence $u=(u_0,\dots,u_p)$ by zero and form its Toeplitz matrix $U_{ij}=u_{j-i}$. All its ordered $2\times2$ minors are nonnegative: when the antidiagonal product is nonzero, the two diagonal indices lie between the outer antidiagonal indices and have the same sum, so the decreasing consecutive ratios give the assertion. For two sequences $u,v$, the product of the Toeplitz matrices corresponds to convolution. The adjacent minor of the product at rows $0,1$ and columns $k,k+1$ is a sum of nonnegative products of minors (Cauchy–Binet; all nonzero summands lie in a finite interval). Choose any $j$ with $0\le j\le p$ and $0\le k-j\le\deg v$. The summand through intermediate columns $j,j+1$ is strictly positive: its two minors are the strict log-concavity inequalities at $j$ and $k-j$, with endpoint minors positive squares under the zero extension. Thus every interior inequality for the product is strict. This proves the theorem. $\square$

**Status.** Complete written proof of the stated special-case theorem; no Lean verification or priority claim. This note addresses §7's third direction, not the first direction treated in the repository's [nonuniform-transform note](NonuniformPendantTransform.md).
