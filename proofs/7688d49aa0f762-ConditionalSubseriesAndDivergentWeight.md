# Conditional convergence and divergence of a second positive series on one ideal-small set

**Source.** Carlos Uzcátegui Aylwin, *Ideals on countable sets: a survey with questions*, Revista Integración, temas de matemáticas 37 (2019), 167–198 ([DOI:10.18273/revint.v37n1-2019009](https://doi.org/10.18273/revint.v37n1-2019009), [arXiv:1902.08677](https://arxiv.org/abs/1902.08677)), Question 8.13 (journal p. 184). Uzcátegui attributes the question to P. Klinga and A. Nowik, *Extendability to summable ideals*, Acta Mathematica Hungarica 152 (2017), 150–160.

**Question.** Suppose an ideal \(\mathcal I\) on \(\omega\) has property \(R\), \(\sum_n a_n\) is a conditionally convergent series of reals, and \(\sum_n b_n=\infty\) with all \(b_n>0\). Must there be \(W\in\mathcal I\) such that \(\sum_{n\in W}a_n\) is conditionally convergent and \(\sum_{n\in W}b_n=\infty\)?

**Answer.** Yes. The proof first constructs a fractional selection supported on two members of the ideal. A finite rounding argument then gives a true subseries having both the desired convergence and the desired divergence.

All subseries below are taken in their original increasing order of indices.

## 1. Two known consequences of property R

We use the exact equivalences in Uzcátegui's Theorem 8.12, following R. Filipów and P. Szuca, *Rearrangement of conditionally convergent series on a small set*, Journal of Mathematical Analysis and Applications 362 (2010), 64–71 ([DOI:10.1016/j.jmaa.2009.07.029](https://doi.org/10.1016/j.jmaa.2009.07.029)), Theorems 3.2–3.3. Property \(R\) (the ideal-restricted rearrangement property) is equivalent both to:

1. \(\mathcal I\) is contained in no summable ideal.
2. Property \(W\): every conditionally convergent real series has a conditionally convergent subseries with its index set in \(\mathcal I\).

In particular, for any nonnegative real weights \((u_n)\) with \(\sum_n u_n=\infty\), there exists \(D\in\mathcal I\) satisfying \(\sum_{n\in D}u_n=\infty\). Indeed the contrary would put \(\mathcal I\) inside the summable ideal
\[
 \{A\subseteq\omega:\sum_{n\in A}(u_n+2^{-(n+1)})<\infty\}.
\]
The added summable positive sequence ensures strictly positive weights, if called for by the convention defining summable ideals, and cannot affect whether a set has divergent weight.

It will suffice at first to find \(W_0\in\mathcal I\) for which \(\sum_{n\in W_0}a_n\) converges (possibly absolutely) and \(\sum_{n\in W_0}b_n=\infty\). If its \(a\)-subseries is already not absolutely convergent, take \(W=W_0\). Otherwise property \(W\) supplies \(D\in\mathcal I\) whose \(a\)-subseries is conditionally convergent. Set \(W=W_0\cup D\), which lies in \(\mathcal I\). The series on \(W_0\setminus D\) is absolutely convergent, and adding it to the series on \(D\) preserves convergence in the original order. Absolute divergence follows from inclusion of \(D\), and \(b\)-divergence follows from inclusion of \(W_0\). Thus \(W\) meets the full original conclusion.

## 2. Construction of small balanced blocks

Write \(a_i^+=\max(a_i,0)\) and \(a_i^-=\max(-a_i,0)\). Both positive series \(\sum_i a_i^+\) and \(\sum_i a_i^-\) diverge, since \(\sum_i a_i\) is conditionally convergent. For each \(m\) let
\[
 \eta(m)=\sup\left\{\left|\sum_{i=u}^{v}a_i\right|:m\leq u\leq v<\omega\right\}.
\]
The Cauchy criterion gives \(\eta(m)\to0\); it bounds every \(|a_i|\) with \(i\geq m\), and it is positive because the series cannot be eventually zero.

Choose \(m_0\) so large that \(\eta(m_0)\leq1/4\). Recursively, once \(m_k\) is chosen, let \(m_{k+1}>m_k\) be the first integer such that
\[
 \sum_{m_k\leq i<m_{k+1}}a_i^+\geq\sqrt{\eta(m_k)}.
\]
This exists by divergence of the positive part. Define the finite consecutive block \(J_k=[m_k,m_{k+1})\), and set
\[
 P_k=\sum_{i\in J_k}a_i^+,\qquad N_k=\sum_{i\in J_k}a_i^-.
\]
By minimality of the endpoint, \(\sqrt{\eta(m_k)}\leq P_k\leq\sqrt{\eta(m_k)}+\eta(m_k)\). Moreover \(|P_k-N_k|\leq\eta(m_k)\). Consequently
\[
 N_k\geq P_k-\eta(m_k)\geq P_k/2>0,
 \qquad P_k+N_k\longrightarrow0.
 \tag{1}
\]
The second inequality in the first statement uses \(\eta(m_k)\leq\sqrt{\eta(m_k)}/2\leq P_k/2\). The second statement follows from the upper bound for \(P_k\), the analogous upper bound \(N_k\leq P_k+\eta(m_k)\), and \(m_k\to\infty\). Thus these consecutive blocks partition a tail of \(\omega\), have two comparable sign masses, and their absolute masses tend to zero. No rate of decay of the individual terms is assumed.

## 3. A fractional selection supported in the ideal

By Section 1 take \(B_0\in\mathcal I\) with \(\sum_{n\in B_0}b_n=\infty\). At least one of its three subsets on which \(a_n\) is positive, negative, or zero has divergent \(b\)-sum. If the zero subset does, take it for \(W_0\) and finish using Section 1. Otherwise restrict to one of the two nonzero signs and discard the finite prefix before \(m_0\); both steps preserve divergence of its \(b\)-sum. Replacing all \(a_i\) by \(-a_i\) if necessary, assume that this restricted set \(B\in\mathcal I\) has only strictly positive \(a_i\). The balanced blocks of Section 2 are constructed for this sign convention.

Let
\[
 p_k=\sum_{i\in B\cap J_k}a_i>0\text{ if }B\cap J_k\ne\varnothing,
 \qquad \beta_k=\sum_{i\in B\cap J_k}b_i .
\]
The values are zero when the common intersection is empty. We have \(\sum_k\beta_k=\infty\) and \(0\leq p_k\leq P_k\leq2N_k\).

For each negative index \(i\in J_k\) define a nonnegative weight
\[
 u_i=\beta_k\frac{a_i^-}{N_k},
\]
and set \(u_i=0\) at all other indices, including the discarded prefix. Since \(N_k>0\), the total of these weights in block \(J_k\) equals \(\beta_k\). Hence their sum is infinite. Use Section 1 again to obtain a set in \(\mathcal I\) of divergent \(u\)-weight, and restrict it to negative indices past the prefix; call the resulting set \(C\in\mathcal I\). Put \(q_k=\sum_{i\in C\cap J_k}a_i^-\). The choice of \(C\) says exactly that
\[
 \sum_{k}\beta_k q_k/N_k=\infty .
 \tag{2}
\]

We now define fractional coefficients \(x_i\in[0,1]\), zero off \(B\cup C\). In a block with \(p_kq_k=0\) put all coefficients equal to zero. This causes no loss for (2), because \(q_k=0\) or \(p_k=0\) (the latter implies \(\beta_k=0\)). Otherwise put
\[
 t_k=\min(1,q_k/p_k),\qquad
 x_i=
 \begin{cases}
 t_k,&i\in B\cap J_k,\\
 t_k p_k/q_k,&i\in C\cap J_k,\\
 0,&\text{otherwise}.
 \end{cases}
\]
In the zero case set \(t_k=0\) as well. Both coefficients are between zero and one. The signed sum in any block is zero, since the positive contribution is \(t_k p_k\) and the negative contribution is its negative. All partial signed sums inside the block have absolute value at most \(P_k+N_k\), which tends to zero by (1). Therefore the fractional series \(\sum_i x_i a_i\) converges to zero.

For every block with \(p_k,q_k>0\), using \(p_k\leq2N_k\) and \(0\leq q_k\leq N_k\), one has
\[
 t_k\geq q_k/(2N_k).
\]
The same inequality holds after multiplication by \(\beta_k\) also in the zero cases. Thus the fractional positive weights diverge:
\[
 \sum_i x_i b_i
 \ \geq\ \sum_k t_k\beta_k
 \ \geq\ \tfrac12\sum_k\beta_k q_k/N_k
 =\infty.
 \tag{3}
\]
We emphasize that the two index sets supporting this construction, \(B,C\), are already in the ideal. There is no selection over countably many separately chosen ideal sets, and no need for a P-ideal hypothesis.

## 4. Finite rounding lemma

**Lemma.** Let \(a_1,\ldots,a_m\) be real numbers, \(b_1,\ldots,b_m\) be nonnegative reals, and \(x_1,\ldots,x_m\in[0,1]\). There are \(y_i\in\{0,1\}\), with \(y_i=x_i\) at every initially integral coordinate, such that
\[
 \sum_{i=1}^m b_i y_i\geq\sum_{i=1}^m b_i x_i
 \quad\text{and}\quad
 \left|\sum_{i=1}^j a_i(y_i-x_i)\right|
 \leq\max_{1\leq i\leq m}|a_i|
 \quad(1\leq j\leq m).
 \tag{4}
\]

**Proof.** Keep all integral coordinates unchanged throughout. At any initially fractional coordinate with \(a_i=0\), round directly to one. This affects no signed sum and cannot decrease the \(b\)-sum. The remaining fractional coordinates have nonzero \(a_i\).

Whenever at least two fractional coordinates remain, let \(i<j\) be the two leftmost. Adjust their current values along the straight line preserving \(a_i x_i+a_j x_j\) until reaching an endpoint of its intersection with the square \([0,1]^2\). The current pair is in the interior of that square, so this intersection is a nondegenerate closed segment with current pair between the endpoints. As \(b_i x_i+b_j x_j\) is linear, at least one endpoint does not decrease it. Choose such an endpoint; at least one of the coordinates becomes integral, and only these two coordinates have changed. Thus each step preserves the full signed sum and does not decrease the total \(b\)-sum. Continue until at most one fractional coordinate remains, and if one remains round it to one. The procedure terminates in at most \(m\) nontrivial steps, keeps initially integral values unchanged, and proves the \(b\)-sum inequality.

Fix any prefix of length \(j\). As long as it contains two or more fractional coordinates, both of the selected leftmost fractional coordinates are within it, so every such adjustment preserves this prefix signed sum exactly. Once the prefix has at most one fractional coordinate left, every other coordinate in that prefix is integral and can never change again. Consequently its signed sum can subsequently change only through that one fixed remaining coordinate. Its total change, including any terminal rounding, is bounded by the absolute value of its coefficient \(a_i\), because its value remains in \([0,1]\). If no fractional coordinate is left, there is no further change. This argument applies to every prefix separately, proving the second inequality in (4). \(\square\)

## 5. Rounding the infinite selection and conclusion

Choose a second partition into consecutive finite blocks (independent of the fine partition of Section 2), with endpoints \(M_0=m_0<M_1<M_2<\cdots\), in such a way that
\[
 \sup_{i\geq M_j}|a_i|\leq2^{-j}\qquad(j\geq0).
\]
Such a choice is possible since \(a_i\to0\), and the initial requirement for \(j=0\) already follows from the choice of \(m_0\). Apply the finite rounding lemma on each interval \([M_j,M_{j+1})\) to \((a_i,b_i,x_i)\) there. Use the resulting integer coefficients \(y_i\) on the whole tail and zero before it. Set \(W_0=\{i:y_i=1\}\).

Since the lemma preserves initially integral coefficients, in particular its input zeros, \(W_0\subseteq B\cup C\). Hence \(W_0\in\mathcal I\), by closure under finite unions and subsets. By (3) and the \(b\)-inequality on every new block, \(\sum_i y_i b_i=\infty\).

The error series \(\sum_i a_i(y_i-x_i)\) converges: its sums over full new blocks have absolute value at most \(2^{-j}\), giving an absolutely convergent series of block sums, and its partial sums within the \(j\)-th block deviate from the preceding boundary sum by at most \(2^{-j}\), tending to zero. This establishes convergence in the original index order, not merely convergence along block endpoints. Since \(\sum_i x_i a_i\) already converges, so does \(\sum_{i\in W_0}a_i=\sum_i y_i a_i\).

Finally Section 1 converts this possibly absolutely convergent subseries to a conditionally convergent one, if required, without losing the divergent \(b\)-sum or membership in \(\mathcal I\). This gives exactly the desired \(W\).

## Scope

No definability, tallness beyond the consequences of property \(R\), or P-ideal closure of \(\mathcal I\) was used. The two standard equivalent consequences of property \(R\) are taken from the cited Filipów–Szuca theorem. The matching of the two weighted sign masses, convergence of the fractional selection, and its utility-preserving finite rounding were proved directly. This yields an affirmative answer to the whole of Question 8.13.


## Verification status

Complete written candidate proof. The exact Question 8.13 and the equivalence Theorem 8.12 were checked against the author's arXiv copy (p. 16). Searches of the literature and Hexagon catalogue (conditional subseries, Uzcategui, Klinga) on 2026-12-27 found no matching answer. No priority or peer-review claim is made.
