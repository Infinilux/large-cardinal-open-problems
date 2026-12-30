# Larger exponential arborescence ratios than the Cayley family (Question 4.5)

Source: Gilman, [Ratios of Bounds on Arborescences](https://arxiv.org/pdf/2612.00800#page=17), Question 4.5. A negative answer has already appeared as a [public finite determinant-certificate refutation](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Graph/Eulerian/CirculantArborescenceRatioRefutation.html) at order 24. Our independent asymptotic proof is stronger (all sufficiently large even orders), but is **not counted as a newly resolved question**. The answer is **negative** even if the question is read as asking whether the indicated Cayley graphs maximize their actual maximum/minimum ratio (not merely whether the paper's exhibited lower-bound base is largest). For all sufficiently large even orders \(N\) we construct a connected simple Eulerian graph with strictly larger ratio.

Write \(\operatorname{arb}(D)\) for the number of directed spanning trees oriented toward a fixed root in a connected Eulerian orientation \(D\) (independent of the root), and \(\operatorname{maxarb}(H),\operatorname{minarb}(H)\) for its extremal values over Eulerian orientations of \(H\).

## 1. A triangle-cycle construction

For \(m\ge3\), let \(H_m\) consist of the simple cycle on vertices \(v_i\) indexed cyclically modulo \(m\) and an extra two-edge path \(v_i-w_i-v_{i+1}\) for every original edge. Thus it has \(N=2m\) vertices, is simple, connected, Eulerian, and each \(v_i\) has degree 4 while each \(w_i\) has degree 2.

Orient each original edge \(v_i v_{i+1}\) and its parallel two-edge path in the forward cyclic direction. In this Eulerian orientation \(D_+\), every nonroot \(v_i\) has two possible outgoing edges, each \(w_i\) has its unique outgoing edge, and every such choice yields a directed tree toward root \(v_0\): paths always move forward around the cyclic sequence of base vertices until they encounter the root, visiting an intermediate vertex only as a forward detour. There are precisely \(2^{m-1}\) trees.

For a second orientation \(D_{\pm}\), orient each triangle as a directed cycle: original edge forward, two-edge detour backward. Every base vertex has one forward and one backward choice, and every intermediate vertex has a unique outgoing edge. Compressing the forced outgoing detours gives a bijection from trees toward root \(v_0\) to trees in the bidirected \(m\)-cycle (if a base vertex chooses its backward edge it uses the intervening path). The latter are exactly the \(m\) undirected spanning trees of the cycle, with their unique edge directions toward the root. Hence \(\operatorname{arb}(D_\pm)=m\), and
\[
 \frac{\operatorname{maxarb}(H_m)}{\operatorname{minarb}(H_m)}
 \ge \frac{2^{m-1}}m=\frac{(\sqrt2)^N}{N}.
 \tag{1}
\]
This already exceeds the exponential base \(3/\mu\approx1.2905\) exhibited in Theorem 1.8 of the source. But that theorem gives only a lower bound on the actual Cayley ratio, so we next bound the latter from above.

## 2. Upper bound for the original family's actual ratio

Let \(X_N=\operatorname{Cay}(\mathbb Z/N\mathbb Z,\{\pm1,\pm2,\pm3\})\), \(N\ge7\). In every Eulerian orientation every nonroot vertex has three outgoing choices, so \(\operatorname{maxarb}(X_N)\le3^{N-1}\).

For any connected Eulerian undirected graph \(X\), write its number of undirected spanning trees as \(\tau(X)\). Every Eulerian orientation satisfies
\[
 \operatorname{arb}(D)\ge\tau(X)/2^{N-1}.
 \tag{2}
\]
Indeed the reduced directed Laplacian is the sum of half the reduced undirected Laplacian (a positive definite symmetric matrix \(S\)) and a real skew-symmetric matrix \(A\), because outdegree equals indegree. Then its determinant is \(\det(S)\det(I+S^{-1/2}AS^{-1/2})\ge\det(S)\): the skew matrix has imaginary eigenvalues in conjugate pairs, each contributing \(1+\lambda^2\ge1\), zero eigenvalues contributing 1. The directed and undirected matrix-tree theorems give (2). Thus
\[
 \frac{\operatorname{maxarb}(X_N)}{\operatorname{minarb}(X_N)}
 \le \frac{6^{N-1}}{\tau(X_N)}. \tag{3}
\]

We compute the exponential growth of \(\tau(X_N)\). For \(z^N=1\), the Fourier Laplacian eigenvalue of the circulant is
\[
 6-z-z^{-1}-z^2-z^{-2}-z^3-z^{-3}
   = |1-z|^2\,Q(z)/z^2,
 \quad Q(z)=z^4+3z^3+6z^2+3z+1.
\]
Indeed multiplication by \(-z^3\) produces \((z-1)^2Q(z)\), and the displayed formula holds for \(|z|=1\). On the unit circle \(Q(z)/z^2=w^2+3w+4>0\) with \(w=z+z^{-1}\) real. The reciprocal polynomial \(Q\) has two outside roots of equal modulus \(r>1\), complex conjugates, and two reciprocal inside roots. To compute \(M=r^2\), use
\[
 z+z^{-1}=\frac{-3\pm i\sqrt7}{2}.
\]
For \(z=re^{i\theta}\) put \(A_0=r^2+r^{-2}\). Its real and imaginary parts give
\[
 \frac{9}{4(A_0+2)}+\frac{7}{4(A_0-2)}=1,\qquad
 A_0^2-4A_0-3=0.
\]
Thus \(A_0=2+\sqrt7\) and
\[
 M=\frac{2+\sqrt7+\sqrt{(2+\sqrt7)^2-4}}2>3\sqrt2 .
\]
For the inequality, the map \(x\mapsto x+x^{-1}\) increases for \(x>1\), and \(2+\sqrt7>3\sqrt2+(3\sqrt2)^{-1}\) (e.g. the former exceeds \(4.6\), the latter is less than \(4.5\)).

Put \(\zeta=e^{2\pi i/N}\). Using \(\prod_{j=1}^{N-1}|1-\zeta^j|^2=N^2\) and the eigenvalue product matrix-tree formula,
\[
 \tau(X_N)=N\prod_{j=1}^{N-1}|Q(\zeta^j)|.
\]
Since \(Q\) is monic, the product including \(j=0\) equals the product of \(|\rho^N-1|\) over its four roots \(\rho\). Each outside root gives \(r^N(1+o(1))\), each inside root gives \(1+o(1)\); removing \(Q(1)=14\) yields
\[
 \tau(X_N)=\frac{N}{14}M^N(1+o(1)).
\]
Substituting into (3) gives the genuine maximal ratio upper bound
\[
 \frac{\operatorname{maxarb}(X_N)}{\operatorname{minarb}(X_N)}
 \le \frac{14}{6N}(6/M)^N(1+o(1)).
\]
The base \(6/M\) is strictly less than \(\sqrt2\). Thus (1) is strictly larger for all sufficiently large even \(N\), not merely larger than the earlier exhibited lower bound. This conclusively negates Question 4.5. It does not determine the largest possible ratio among all Eulerian graphs, which remains a different optimization problem. Independent mathematical checking completed; this is an independent strengthening of an existing answer, not a claim to resolve a previously unanswered question.
