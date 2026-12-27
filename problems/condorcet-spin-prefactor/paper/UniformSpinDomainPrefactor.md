# An improved uniform multiplicative factor for spin Condorcet domains

**Status:** complete candidate answer to the multiplicative-factor part of the open question in Section 5.3 of A. Karpov, K. Markström, P. Moros, S. Riis and B. Zhou, *Spin recurrences and the asymptotic growth of Condorcet domains*, [arXiv:2612.32241v1](https://arxiv.org/abs/2612.32241). The argument uses their proven asymptotic and boundary-matrix estimates, and supplies a new choice of terminal trees together with a finite exact certificate. It does not improve their exponential base, and the new computation is not claimed to be Lean-formalized.

## 1. Statement

Let
\[
\Lambda=2.234880316362\ldots
\]
be the exponential constant from Theorem 4.1 of the cited paper (abbreviated KMMRZ below). Their Theorem 5.2 gives a coherent spin Condorcet domain on each \(N\geq1\) alternatives with at least \(0.2029\Lambda^N\) orders. They ask in Section 5.3 whether other trees or spin assignments improve the exponential growth rate or multiplicative factor.

**Theorem.** For every integer \(N\geq1\) there is an ordered full binary tree and a binary leaf-spin assignment whose spin domain has at least
\[
\boxed{\quad 0.26835\,\Lambda^N\quad}
\]
linear orders. In particular this is a uniform lower bound for coherent, peak-pit and unrestricted Condorcet domains.

The coefficient is the exact rational \(5367/20000\), more than \(32\%\) larger than \(0.2029\). The base \(\Lambda\) is unchanged. The bound concerns **every** \(N\), not only the dyadic sequence. It exceeds the asymptotic factor \(A=0.237614467598\ldots\) of the original balanced alternating family, but does not exceed the paper's separate flipped-end-spin dyadic factor \(A'\approx0.30484\).

## 2. Boundary counts and terminal seeds

We use the exact spin-domain construction of KMMRZ Definition 2.1. The leaves in planar order are labeled \(1,\ldots,n\); an internal node has adjacent left and right intervals \(L<R\). Its crossing triple rules are:

* For \(a<b\) in \(L\) and \(c\in R\): impose \(1N3\) when the spins of \(a,b\) agree, and \(3N1\) otherwise.
* For \(a\in L\) and \(b<c\) in \(R\): impose \(3N1\) when the spins of \(b,c\) agree, and \(1N3\) otherwise.

Here \(1N3\) means that \(a\) is never last among the three, and \(3N1\) means that \(c\) is never first. Each triple is handled at the lowest common ancestor of its leaves. KMMRZ Theorem 2.7 proves that every such tree and spin assignment yields a unitary, inclusion-maximal coherent Condorcet domain.

A head (respectively tail) of an order is its longest prefix (respectively suffix) that is an initial (respectively terminal) increasing segment of one of the two spin chains. Let \(h(\pi)\), \(t(\pi)\) be their lengths. For a domain \(X\) put
\[
 Q_X(i,j)=|\{\pi\in X:h(\pi)\geq i,\ t(\pi)\geq j\}|
\]
on nonnegative integer indices, with zero padding. Let \(e_0=(1,0,0,\ldots)^\top\) and \(v_X=Q_Xe_0\). Thus \(v_X(0)=|X|\), and \(v_X(i)\) counts orders with heads of length at least \(i\).

Define \(T\) by
\[
 T_{00}=1,\quad T_{i0}=T_{0i}=0\ (i\geq1),\quad
 T_{ij}=\binom{i+j-2}{i-1}\ (i,j\geq1).
\]
Write \(D_n\) for the KMMRZ balanced alternating-spin domain on \(n=2^k\) leaves, \(Q_n=Q_{D_n}\), and \(d_n=|D_n|\).

Instead of using the last three binary blocks (sizes \(1,2,4\)) separately or leaving an empty terminal segment, use one of the following eight **nonempty** terminal trees. A leaf is specified by its spin \(0\) or \(1\); a pair of parenthesized trees specifies their ordered join. The labels of the resulting leaves are their planar positions, not the repeated spin symbols.

| Size \(r\) | Ordered spin tree \(B_r\) | Head vector \(v_r=Q_{B_r}e_0\) |
|---:|:---|:---|
| 1 | \(\texttt{0}\) | \((1,1)\) |
| 2 | \(\texttt{(1,1)}\) | \((2,1,1)\) |
| 3 | \(\texttt{(1,(1,1))}\) | \((4,2,1,1)\) |
| 4 | \(\texttt{(1,(0,(0,0)))}\) | \((8,8,2,1)\) |
| 5 | \(\texttt{(1,((0,0),(0,0)))}\) | \((17,17,4,2,1)\) |
| 6 | \(\texttt{(((0,1),(0,1)),(1,1))}\) | \((38,38,14,3,1)\) |
| 7 | \(\texttt{(((0,1),(1,(0,0))),(0,0))}\) | \((83,83,28,7,3,1)\) |
| 8 | \(\texttt{((((0,1),(1,(0,0))),1),(1,1))}\) | \((179,179,62,26,4,1)\) |

The head vectors are verified by exhaustive direct enumeration of the permutations on each seed, using the triple rules above, not by assuming any boundary recurrence for arbitrary seeds. The attached exact checker tests \(1!+\cdots+8!=46\,233\) permutations, includes a check that each triple receives precisely one rule, and tests the lengths of the initial increasing color-chain segments. The seed choices need not be optimal; the displayed seeds suffice.

The pure single-spin seeds of sizes two and three are legitimate spin domains by the same Definition 2.1 and Theorem 2.7. Their use at the last join causes no issue with the stronger boundary-matrix inequality, as explained next.

## 3. Construction for arbitrary \(N\)

Set \(r=1+((N-1)\bmod 8)\), so \(1\leq r\leq8\). In particular the terminal block has size **8** rather than zero when \(8\mid N\). Write \(N-r\) in decreasing binary powers:
\[
 N-r=n_1+\cdots+n_q,\qquad n_1>\cdots>n_q\geq8.
\]
This list is empty for \(N\leq8\). Use the balanced alternating tree on each consecutive block of size \(n_i\) and the tree \(B_r\) on the terminal interval of size \(r\). Join the consecutive blocks from left to right in order. All dyadic blocks contain both spins, and the spin assignment on the last block is the indicated seed assignment.

By KMMRZ Lemma 5.1 the spin join has exact size
\[
 |J(X,Y)|=e_0^\top Q_XTQ_Ye_0
\]
for any pair of colored blocks, and has \(Q_{J(X,Y)}\geq Q_XTQ_Y\) entrywise if both blocks contain both spins. Thus all joins of dyadic blocks may use the entrywise inequality. At the final join with \(B_r\), we use only the exact-size identity; no assumption of both spins on \(B_r\) is needed. Nonnegativity permits substitution of the preceding entrywise inequalities. The size of the constructed domain is therefore at least
\[
 L(N):=e_0^\top Q_{n_1}T\cdots TQ_{n_q}T v_r,             \tag{1}
\]
where for \(q=0\) this means \(v_r(0)\).

For \(1\leq s\leq512\) define \(x_s\) as the corresponding terminal product vector: take \(r_s=1+((s-1)\bmod 8)\), use the decreasing binary expansion of \(s-r_s\), and multiply the balanced matrices separated by \(T\) on the left of \(v_{r_s}\). Equivalently, use the recursion
\[
 x_s=v_s\quad(1\leq s\leq8),\qquad
 x_s=Q_b T x_{s-b}\quad(9\leq s\leq512),\quad
 b=2^{\lfloor\log_2(s-1)\rfloor}.                         \tag{2}
\]
Indeed, when \(s\geq9\), \(b\) is the largest binary power in \(s-r_s\). Subtracting it preserves \(r_s\) and gives a strictly smaller positive index.

Split \(n_1,\ldots,n_q\) into the \(p\) large terms at least 512 and the remaining terms below 512. Put
\[
 s=N-\sum_{i=1}^{p}n_i
   =((N-r)\bmod512)+r.
\]
Because \(N-r\) is divisible by 8, its remainder modulo 512 belongs to \(\{0,8,\ldots,504\}\), so \(1\leq s\leq512\). This includes \(s=512\) if \(512\mid N\); in that case \(r=8\), \(N-r\equiv504\pmod{512}\), and the small-block remainder is \(504+8\). The binary expansion of \(s-r\) uses only powers at most 256, exactly those remaining from \(N-r\). Hence (1) is simply
\[
 L(N)=
 \begin{cases}
 x_s(0), & p=0,\\
 e_0^\top Q_{n_1}T\cdots TQ_{n_p}T x_s, & p\geq1.
 \end{cases}                                             \tag{3}
\]
For \(N\leq512\) there are no large terms, so \(s=N\) and the first case applies, including \(N=512\).

## 4. Analytic reduction to the exact certificate

We use the rigorous large-block estimates in KMMRZ Section 5.1, rather than asserting any asymptotic for the new seeds. Put
\[
 A=0.237614467598\ldots,\quad R=1/A,\quad
 z=201/100,\quad D=10^{-15},\quad S=8.0002\cdot10^{-15}.
\]
The constants \(D,S\), as in their proof of Theorem 5.2, are exact rationals. Write \(P_n=Q_n/d_n,\ u_n=P_ne_0\), and use the weighted norms \(\|x\|_z=\sum_i z^i|x_i|\). Their equation (10) and the inequality \(T_{ij}\leq z^{i+j}\) give
\[
 |y^\top Tx|\leq \|y\|_z\|x\|_z.
\]
For decreasing distinct dyadic terms \(n_1,\ldots,n_p\geq512\), their estimates (19)–(20) show that
\[
 w_p^\top:=e_0^\top P_{n_1}T\cdots T P_{n_p}
      =c_p u_{n_p}^\top+g_p^\top
\]
with
\[
 \begin{split}
 c_p&\geq R^{p-1}(1-16S)(1-40D),\\
 \|g_p\|_z&\leq 5D c_p,\\
 \prod_{i=1}^p d_{n_i}
   &\geq R^{-p}\Lambda^{N-s}(1-16S),\\
 \|u_{n_p}-u_{512}\|_z&\leq S.
 \end{split}                                             \tag{4}
\]
These estimates depend only on the large terms, not on the vector multiplied on the right. Consequently for any nonnegative vector \(x_s\) from (2),
\[
 w_p^\top T x_s\geq
 c_p\left(u_{512}^\top T x_s-(S+5D)\|x_s\|_z\right).
\]
Once the bracket is known to be nonnegative, multiplying by the lower bounds in (4) gives
\[
 L(N)\geq A(1-16S)^2(1-40D)\Lambda^{N-s}
       \left(u_{512}^\top T x_s-(S+5D)\|x_s\|_z\right).
                                                               \tag{5}
\]
This is KMMRZ's equation (21), used with our new residual vector, and its derivation above makes explicit that the changed terminal tree does not affect its hypotheses.

By their exact rational enclosures in (6), the constants
\[
 A_-=0.23761446759846,\qquad
 \Lambda_+=2.2348803163620273
\]
satisfy \(A>A_-\) and \(\Lambda<\Lambda_+\).

Thus, writing \(c=5367/20000\), it suffices to verify the following **finite rational inequalities** for each \(s=1,\ldots,512\):
\[
 \begin{aligned}
 x_s(0)&\geq c\Lambda_+^s,\\
 A_-(1-16S)^2(1-40D)
 \left(u_{512}^\top T x_s-(S+5D)\|x_s\|_z\right)
  &\geq c\Lambda_+^s .
 \end{aligned}                                                \tag{6}
\]
In the case \(p=0\), the first inequality and \(s=N\) prove the desired size bound from (3). In the case \(p\geq1\), the second inequality in particular makes the bracket in (5) positive, proving
\[
 L(N)\geq c\,\Lambda^{N-s}\Lambda_+^s
         \geq c\,\Lambda^N .
\]
No limit argument for the modified terminal sequence is needed.

## 5. Exact finite verification

The accompanying Python file [`check_prefactor.py`](../check/check_prefactor.py) uses only the standard library and exact integer and rational arithmetic. It verifies (6) using the following recurrence from KMMRZ equations (7)–(9): if \(n=2m\) is a power of two and \(Q_n\) is supported on \(\{0,\ldots,m\}^2\), the top-left block of \(Q_{2n}\) is \(Q_nTQ_n\), and the remaining blocks are
\[
 \begin{aligned}
 Q_{2n}(m+p,j)&=\sum_{t=p}^m
       \binom{m+t-p-1}{m-1}Q_n(t,j)
       &&(1\leq p\leq m,\ 0\leq j\leq m),\\
 Q_{2n}(m+p,m+q)&=2\binom{2m-p-q}{m-p}
       &&(1\leq p,q\leq m),
 \end{aligned}
\]
with the transpose giving the other side strip. The starting matrix \(Q_2\) is \(2\) in each entry of a \(2\times2\) matrix. The code independently verifies the published sizes for \(n=2,4,8,16,32,64\) and computes \(Q_{512}\) exactly.

For efficiency, the inner product in (6) is computed from integer dot products: its numerator is
\[
 \sum_j x_s(j)\sum_{i=0}^{256} Q_{512}(i,0)T_{ij},
\]
and its denominator is \(Q_{512}(0,0)\). The weighted norm and all displayed constants use exact fractions. The code asserts both inequalities for every \(s\) in the range; no floating-point comparisons enter the certificate.

A complete run produced:

~~~text
Q 2 count 2
Q 4 count 8
Q 8 count 168
Q 16 count 95216
Q 32 count 35793624160
Q 64 count 5348038114589000108736
Seed 1 head count [1, 1]
Seed 2 head count [2, 1, 1]
Seed 3 head count [4, 2, 1, 1]
Seed 4 head count [8, 8, 2, 1]
Seed 5 head count [17, 17, 4, 2, 1]
Seed 6 head count [38, 38, 14, 3, 1]
Seed 7 head count [83, 83, 28, 7, 3, 1]
Seed 8 head count [179, 179, 62, 26, 4, 1]
permutations tested: 46233
standalone checks: 512 attached checks: 512
verified uniform prefactor 5367/20000
~~~

The SHA-256 of the exact checker bytes is \(\texttt{3f5ba9e7f7dc543edbbeeb30c40648607d48e5f2cd2a0daa4c8246dc4893da26}\).

By (1)–(6) the theorem follows. Every constructed tree and spin assignment yields a coherent domain by KMMRZ Theorem 2.7, and coherence implies the peak-pit property. The uniform multiplicative-factor improvement therefore has the asserted scope. \(\square\)

## 6. Attribution and limits

This result relies on the original authors' boundary shuffle rule, recurrence and certified analytic estimates; those are not claimed as new proofs. The terminal selection differs from their globally alternating construction and answers the multiplicative-factor part of their Section 5.3 open question affirmatively. The original flipped-spin estimate \(A'\approx0.30484\) only concerns powers of two, whereas our new coefficient holds for every positive integer. We make no claim to improve \(\Lambda\), to determine its algebraicity, or to optimize the resulting uniform coefficient.

The repository and public indexes were checked for the exact arXiv identifier, source section, and relevant terms before preparing this result, including WRS's available paper and answer catalogues, Hexagon's publicly indexed results, Aixiv and Transoperability. No preceding matching answer to this concrete uniform-factor improvement was located; an exhaustive live Hexagon catalogue check was not available in this round. This remains a paper-proof candidate, not a claim of peer review or assured priority.

**Source.** A. Karpov, K. Markström, P. Moros, S. Riis and B. Zhou, *Spin recurrences and the asymptotic growth of Condorcet domains*, [arXiv:2612.32241v1](https://arxiv.org/abs/2612.32241), Definition 2.1, Theorem 2.7, Theorem 4.1, equations (7)–(10), Lemma 5.1, and Theorem 5.2 with equations (19)–(22); Section 5.3 states the open question. [PDF](https://arxiv.org/pdf/2612.32241v1).
