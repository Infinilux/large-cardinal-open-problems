# No first HOD powerset disagreement at a singular cardinal of uncountable cofinality under cardinal correctness

**Status (corrected 2027-01-02):** rediscovery of an already known negative answer, **not a new solved problem**. [arXiv v2, Remark 3.25](https://arxiv.org/html/2608.24190v2#S3.SS3), dated 2026-11-20, explicitly credits Zhixing You with the cardinal-correct answer and the rank-level/powerset coding argument. The draft was based on v1; its provisional 4.14 full-answer rating is withdrawn. The local condition (*) in §1 is phrased using the internal HOD continuum rather than the ambient continuum, and the tree branch consequence in §4 is retained as a separately labeled follow-up observation only, pending independent scope and priority checks. No Lean verification or independent review.

**Original question:** T. Benhamou, J. Cummings, Y. Hayut, G. Goldberg and A. Poveda, *Compactness phenomena in HOD and the Optimality of Magidor's Covering theorem*, [arXiv:2608.24190v1, §5, Question 5.1](https://arxiv.org/html/2608.24190v1#S5). They ask whether a singular cardinal of uncountable cofinality can be the first powerset disagreement between HOD and V when HOD is cardinal-correct. Their Theorem 3.21 excludes this under the additional inequality \(2^{\operatorname{cf}(\kappa)}<\kappa\). The following reproduces the now-known answer, recording the alternative local hypothesis separately. The unrestricted [v2 Question 6.1](https://arxiv.org/html/2608.24190v2#S6) is not answered.

## 1. A local criterion

Work in ZFC. Let \(H=\mathrm{HOD}^V\), and for an uncountable regular cardinal \(\mu\) suppose that
\[
\mathcal P(\mu)^H=\mathcal P(\mu)^V.
\]
Put \(a=(2^\mu)^H\) (an ordinal that is a cardinal in \(H\)) and \(b=2^\mu\) in \(V\). Consider the following single successor condition:
\[
(a^+)^H=b^+.\tag{*}
\]
Here powers, cardinal comparisons and successors not marked \(H\) are evaluated in \(V\). We do not assume \(a=b\).

**Coding lemma.** If \((*)\) holds, \(\theta<b^+\) is an ordinal, and \(h:\mu\to\theta\) is any function in \(V\), then \(h\in H\).

Indeed, as \(\theta<(a^+)^H\), \(H\) has an injection \(e:\theta\to\mathcal P(\mu)^H\) (with the empty domain case harmless). Fix in \(H\) a bijection \(d:\mu\times\mu\to\mu\). Both are genuine sets of \(H\). Encode \(h\) by
\[
z=\{d(i,\xi): i<\mu,\ \xi\in e(h(i))\}\subseteq\mu.
\]
By powerset agreement \(z\in H\). In \(H\), reconstruct for each \(i<\mu\) the set \(z_i=\{\xi<\mu:d(i,\xi)\in z\}\) and then take the unique preimage of \(z_i\) under \(e\). These computations are absolute and give \(h\in H\). This is a coding of values in an ordinal of ambient size at most \(2^\mu\), not an assumption of closure under arbitrary \(\mu\)-sequences.

The condition \((*)\) follows from global cardinal correctness of \(H\): the ordinal \(a\) is the size, in \(H\), of precisely the same power set as in \(V\). An \(H\)-bijection witnesses \(|a|^V=b\); cardinal correctness makes \(a\) a \(V\)-cardinal, hence \(a=b\), with the same successor. Without global correctness one always has \(b\le a<b^+\), and \((a^+)^H\le b^+\), since a \(V\)-cardinal is also a cardinal in the inner model \(H\).

## 2. Ordinal-definable families of eventually different functions

**Lemma.** Under the assumptions of §1, suppose \(F\) is an ordinal-definable set of functions \(f:\mu\to\mathrm{Ord}\), such that for every distinct \(f,g\in F\) the set of \(i<\mu\) with \(f(i)=g(i)\) is bounded in \(\mu\). Then \(F\subseteq H\).

Define \(f\prec g\) when \(f(i)<g(i)\) for all sufficiently large \(i<\mu\). This is a well-founded strict relation on \(F\). Otherwise, Choice gives a decreasing \(\omega\)-sequence \(\langle f_n:n<\omega\rangle\). The countably many eventual bounds have a common bound \(i_0<\mu\) because \(\mu\) is regular uncountable. Evaluating at \(i_0\) gives an impossible descending sequence of ordinals. Let \(r(f)\) be the well-founded rank, and set \(F_\rho=\{f\in F:r(f)=\rho\}\). Each level is OD from the defining ordinal parameters of \(F\) and \(\rho\).

Each rank level has cardinality at most \(b=2^\mu\). For if it contained distinct \(\langle f_\alpha:\alpha<b^+\rangle\), then for \(\alpha<\beta\) there would exist an \(i<\mu\) with \(f_\alpha(i)>f_\beta(i)\): if not, eventual difference would give \(f_\alpha\prec f_\beta\), contradicting equality of ranks. Color each pair \(\{\alpha,\beta\}\) by the least such \(i\). Erdős–Rado, \((2^\mu)^+\to(\mu^+)^2_\mu\), gives a homogeneous set of cardinality \(\mu^+\); along its first \(\omega\) members in increasing order the values at the common coordinate strictly descend. Contradiction.

For a nonempty level let
\[
 A_\rho=\bigcup_{f\in F_\rho}\operatorname{ran}(f),\qquad
 \theta_\rho=\operatorname{otp}(A_\rho),\qquad
 p_\rho:A_\rho\cong\theta_\rho
\]
be the unique order isomorphism with the increasing ordinal order. The size bound yields \(|A_\rho|\le b\cdot\mu=b\), hence \(\theta_\rho<b^+\). Unlike the argument requiring \(b<\kappa\), we do not require that this ordinal lie below any proposed first disagreement cardinal.

Crucially, \(A_\rho\) is an OD set of ordinals, hence in \(H\). Its order isomorphism \(p_\rho\) is OD and belongs to \(H\) as well. For any \(f\in F_\rho\), the function \(p_\rho\circ f:\mu\to\theta_\rho\) is in \(H\) by the coding lemma, so \(f=p_\rho^{-1}\circ(p_\rho\circ f)\in H\). This completes the proof. There was no use of an arbitrary wellordering of \(F_\rho\) as an OD parameter: the enumeration used in the partition argument is only a cardinality argument.

The rank bound, based on eventual domination and Erdős–Rado, is precisely the idea used in the proof of Benhamou et al., Theorem 3.21 (Claim 3.23). The rank-level coding step is also in v2 Remark 3.25, credited there to Zhixing You. The precise internal-continuum formulation (*) is a follow-up observation; no originality is asserted.

## 3. Answer to Question 5.1

**Theorem.** Suppose \(\kappa\) is singular with \(\mu=\operatorname{cf}(\kappa)>\omega\), and all subsets of all ordinals below \(\kappa\) belong to HOD. If
\[
 \big((2^\mu)^{\mathrm{HOD}}\big)^{+\mathrm{HOD}}=(2^\mu)^+,
\]
then \(\mathcal P(\kappa)\subseteq\mathrm{HOD}\).

First, for every \(\alpha<\kappa\), \(\operatorname{cf}^H(\alpha)=\operatorname{cf}^V(\alpha)\). Any cofinal sequence of least order type in \(\alpha\) can be recovered from its range, a subset of \(\alpha\), which is in \(H\) by hypothesis; conversely cofinality cannot be smaller in the inner model. Apply [Benhamou et al., Theorem 3.20](https://arxiv.org/html/2608.24190v1#S3.SS3) to obtain
\[
 \operatorname{cf}^H(\kappa)=\operatorname{cf}^V(\kappa)=\mu.
\]
This is a preprint input, itself deduced there from Goldberg–Poveda's 2025 compactness theorem for cofinalities in HOD. It does not rely on the inequality \(2^\mu<\kappa\), Theorem 3.21, or Question 5.1. Thus we may choose in \(H\) an increasing cofinal sequence \(\langle\delta_i:i<\mu\rangle\) in \(\kappa\).

Let \(B=\bigcup_{\alpha<\kappa}\mathcal P(\alpha)\). Computed in \(H\) this is the very same set by the hypothesis. Use Choice **inside \(H\)** to fix a bijection \(t:\theta\to B\) for an ordinal \(\theta\). In particular \(t\in H\subseteq\mathrm{OD}\). For every \(X\subseteq\kappa\), let
\[
 f_X(i)=t^{-1}(X\cap\delta_i)\qquad(i<\mu).
\]
The map \(X\mapsto f_X\) and the set \(F=\{f_X:X\subseteq\kappa\}\) are OD, since the two fixed parameters are HOD and hence OD. If \(X\ne Y\), choose \(\xi\) in their symmetric difference. All sufficiently large \(\delta_i\) contain \(\xi\), so \(f_X(i)\ne f_Y(i)\) on a tail. Also \(\mathcal P(\mu)^H=\mathcal P(\mu)\) since \(\mu<\kappa\).

Now §2 gives \(f_X\in H\) for every \(X\subseteq\kappa\). Inside \(H\), Replacement and Union recover
\[
 X=\bigcup_{i<\mu} t(f_X(i)).
\]
Thus every such \(X\) belongs to \(H\), as claimed.

In particular, if \(H\) is cardinal-correct then the successor condition follows from §1, and the first disagreement \(\Delta(H,V)=\kappa\) at any singular cardinal with uncountable cofinality is impossible. This recovers the known negative answer to the original v1 Question 5.1 in ZFC. It does not answer the revised, unrestricted v2 Question 6.1.

**Necessary local obstruction in general.** If \(\Delta(H,V)=\kappa\) at singular \(\kappa\) with \(\operatorname{cf}(\kappa)=\mu>\omega\), then
\[
 2^\mu\ge\kappa,
 \qquad ((2^\mu)^H)^{+H}<(2^\mu)^+.
\]
The first inequality is the authors' Theorem 3.21; the second is our theorem combined with the comparison of successors at the end of §1. Thus a potential first disagreement must entail a specific failure at the successor of the HOD continuum of its cofinality, not just a large continuum. This statement does not require global cardinal correctness.

## 4. Further consequence: branches of HOD trees

Under the local hypotheses of §1, every cofinal branch (a downward-closed branch meeting every level) of a tree \(T\in H\) of height \(\mu\) belongs to \(H\). Fix a wellordering of the nodes and its enumeration in \(H\). For each such branch take, at each level, the ordinal index of its unique node. Two distinct branches have different nodes on a tail by the tree order. The collection of associated functions is OD; apply §2 and recover the branch from its function and the enumeration. Neither a level-width bound nor a hypothesis that the collection of all branches is itself in \(H\) is required. For example, if a function \(h:\mu\to\theta\) has \(h\restriction\xi\in H\) for all \(\xi<\mu\), apply this consequence to the \(H\)-tree of such initial segments (defined inside \(H\) from \(\mu,\theta\)) to infer \(h\in H\). This is a bounded-length approximation consequence; it is not an assertion of full sequence closure.

## 5. Scope and corrected priority

* The original v1 question was already answered in the authors' updated [v2 Remark 3.25](https://arxiv.org/html/2608.24190v2#S3.SS3), which credits Zhixing You. Its rank-level and unchanged-powerset coding idea is the same as this rederivation. The v2 question 6.1 no longer includes cardinal correctness and remains outside this result.
* The cofinality input originates in [Goldberg–Poveda, Compactness phenomena in HOD, Forum Math. Sigma 13 (2025), e118](https://doi.org/10.1017/fms.2025.10070). Neither the cofinality theorem nor the core cardinal-correct answer belongs to this project.
* The internally formulated successor criterion and tree branch observation are separately retained as possible follow-up scope; they may themselves be known or immediate consequences. No new full-answer score or solved-question count is assigned.
* Earlier searches based on v1 missed the author's v2; this correction supersedes those priority claims.

中文说明：原 Q5.1 的全局基数正确情形及秩层短幂集编码已在作者 v2 Remark 3.25 明确归功于 Zhixing You。本稿属于复现，不计原创全解，不保留原暂评 4.14。仅保留内部 HOD 幂集后继条件与树分支观察作为待核范围和先案的后续小结，不声称解决 v2 的无条件 Q6.1。
