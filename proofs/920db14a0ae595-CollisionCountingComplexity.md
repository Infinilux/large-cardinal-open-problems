# Exact collision probability is #P-complete, even with two columns

**Source.** Bill Kay and Ryan S. Bennink, Section 2 of Aksoy et al., *Seven open problems in applied combinatorics*, J. Comb. 14 (2023), 559–601, [Open Problem 2.3, preprint p. 16](https://arxiv.org/pdf/2303.11464#page=16). The original asks whether its numerical Computational Problem is NP-complete for arbitrary collections \(A\). We resolve the exact numerical complexity in the usual function/counting model: the numerator is #P-complete under polynomial-time counting reductions, even on explicit weight-two vectors with a fixed two-column input. An exact rational probability is polynomial-time equivalent to this count. The problem as printed is not a decision problem, so NP-completeness is not the appropriate classification of the exact value. Candidate paper proof, awaiting external review.

## 1. Problem and counting model

Write \(A=(a_1,\dots,a_m)\), where each \(a_i\in\{0,1\}^n\) is explicitly supplied. Independently sample two \(n\times t\) binary matrices \(X,Y\) uniformly. In the notation of §2 of the source,
\[
 m_i(X)=\sum_{j=1}^t\langle a_i,X_{\cdot j}\rangle_{\mathbb F_2}.
\]
The outer sum here is over integers and each inner product is in \(\{0,1\}\). Set
\[
 N(A,t)=\#\{(X,Y):m_i(X)=m_i(Y)\text{ for every }i\}.
\]
The required probability is \(N(A,t)/2^{2nt}\). In the usual polynomial-size matrix model (e.g. \(t\) provided in unary, or \(t\) fixed) the function is in #P: guess the two matrices and check all sums. The reduction below already fixes \(t=2\), and so does not depend on the convention for encoding an unrestricted \(t\) in binary. In binary-\(t\) encoding an explicitly written exact numerator or denominator may itself have exponential length, and we do not assert #P membership for that encoding.

## 2. Weighted-two masks give graph-homomorphism counting

Let \(G=([n],E)\) be an arbitrary finite simple graph. For every edge \(uv\in E\), include exactly the mask \(e_u+e_v\) in \(A\). Such a mask has weight two. For each vertex \(v\), let \(x_v,y_v\in\{0,1\}^t\) denote its rows in \(X,Y\). The corresponding constraints are precisely
\[
 d_H(x_u,x_v)=d_H(y_u,y_v)\qquad(uv\in E),
\]
where \(d_H\) is Hamming distance. This is the pair-of-rows mismatch interpretation in the source's Example 2.6, now with an arbitrary graph of selected pair masks.

Define a finite looped undirected graph \(H_t\) on pairs \((x,y)\in\{0,1\}^t\times\{0,1\}^t\), where two pairs are adjacent iff
\[
 d_H(x,x')=d_H(y,y').
\]
Every vertex has a loop. The assignments of row pairs to vertices are in bijection with pairs of matrices. Under this bijection the constraints exactly enforce graph homomorphisms from \(G\) to \(H_t\). Consequently
\[
 N(A(G),t)=\operatorname{Hom}(G,H_t).
\]
No weights, interpolation or approximate simulation is used in this identity.

## 3. Hardness for every fixed \(t\ge2\)

For \(t\ge2\), consider the three vertices of \(H_t\)
\[
 v_0=(0^t,0^t),\qquad v_1=(e_1,e_1),\qquad v_2=(e_1+e_2,0^t).
\]
Here the first \(e_i\)'s denote distinct coordinate unit vectors of length \(t\). The first and second are adjacent (both Hamming distances equal 1), as are the second and third (again both equal 1). The first and third are not adjacent (the distances are 2 and 0). Hence a connected component of \(H_t\) is reflexive but not complete.

By the [Dyer–Greenhill graph-homomorphism counting dichotomy, Random Structures & Algorithms 17 (2000), 260–289](https://doi.org/10.1002/1098-2418%28200010/12%2917%3A3/4%3C260%3A%3AAID-RSA5%3E3.0.CO%3B2-W), exactly counting homomorphisms from an input graph to a fixed undirected looped target is #P-hard unless every target component is an isolated loopless vertex, reflexive complete graph, or complete loopless bipartite graph. Our target is in the hard case for every fixed \(t\ge2\). The explicit polynomial-time map \(G\mapsto A(G)\) above is count-preserving. Thus \(N(A,t)\) is #P-complete for each such \(t\), even restricted to masks of weight two. In particular this answers the unrestricted explicit-mask problem.

For \(t=2\) one may also see the target concretely. Its vertex group \(\mathbb F_2^4\) has allowed differences \((0,0)\), the four pairs of weight-one two-bit vectors, and \((11,11)\). There are two parity components; quotient each by the twin shift \((11,11)\) to obtain a four-cycle with a loop on every vertex. Each twin class has size two. Hence if \(G\) has \(c\) connected components,
\[
 N(A(G),2)=2^{n+c}\operatorname{Hom}(G,C_4^{\mathrm{ref}}).
\]
This is an equivalent transparent fixed-target hardness reduction. The direct noncomplete-component proof already establishes the result for all fixed \(t\ge2\).

## 4. Boundary and interpretation

For \(t=1\) even arbitrary masks are easy. The constraints reduce to \(A^\top(x+y)=0\) over \(\mathbb F_2\). With \(r=\operatorname{rank}_{\mathbb F_2}(A)\) there are \(2^{2n-r}\) ordered pairs and the probability is \(2^{-r}\). Thus one versus two columns is a sharp complexity boundary for worst-case explicit mask collections.

For all instances with polynomially represented \(t\), computing the rational probability exactly and computing the count are polynomial-time interconvertible by multiplying or dividing by the known power of 2. The decision question "does any such pair exist?" is trivial because \(X=Y\) always works; the threshold problem is a separate decision variant not posed with a threshold in the original source. In particular we do not identify NP-completeness of a decision language with #P-completeness of a function. The #P result answers the computational-complexity intent of Open Problem 2.3 as stated for the exact probability.

This proof does not claim to solve Question 2.1 for all masks of weight at most \(k\), Question 2.2's complete classification of tractable families, or Question 2.4 on approximation. It uses the authors' mismatch interpretation and the classical homomorphism dichotomy with attribution; the contribution is the exact graph encoding and classification for the authors' quantity.

## Source audit

The original Section 2, definition of the modular inner product with integral outer sum, Example 2.6 and Open Problem 2.3 were checked in the [preprint](https://arxiv.org/pdf/2303.11464#page=16) and journal version. The WRS paper and answers JSON index (13,537 papers, 19,716 answers as of 27 Dec 2026 UTC) was searched for the source identifier, title and commutative circuit collision-probability terms; it yielded no matching answer. TruReTuring's detailed list has a same-paper result on the asynchronous-iteration question, not the exact collision probability. Additional title, author, problem-number and precise #P/homomorphism searches found the original paper, background literature and the classical Dyer–Greenhill theorem, without a matching published application to this question. This is a bounded search and not a claim of global priority.
