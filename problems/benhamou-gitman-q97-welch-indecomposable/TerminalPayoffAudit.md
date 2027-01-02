# Audit: exact terminal payoff for strong Welch games

**Status (2027-01-02):** clarification and elementary obstruction, not a separate scored problem or a new independent review.

The literal wording of Benhamou–Gitman [Definition 8.1(2)](https://arxiv.org/html/2504.00119v2#S8) describes the union of the replies as an ultrafilter on the generated algebra. By contrast, Foreman–Magidor–Zeman [Games with Filters I, introduction](https://arxiv.org/html/2009.04074v4) explicitly requires an extension of that union to a uniform \(\kappa\)-complete ultrafilter on the generated algebra. These cannot simply be identified at limits of cofinality less than \(\kappa\). The proof in [ArbitraryOrdinalLengths.md](ArbitraryOrdinalLengths.md) establishes the latter, substantive interpretation, not that the union itself contains every new decision in the generated algebra.

Here is a complete check of the distinction for the algebra challenger.

**Proposition.** Assume \(\kappa\) inaccessible and \(0<\delta\leq\kappa^+\). If \(\delta\) is a limit with \(\mu=\operatorname{cf}(\delta)<\kappa\), the judge cannot have a winning strategy in the literal-union version of the Welch algebra game, even at a measurable \(\kappa\). If \(\delta\) is a successor or \(\operatorname{cf}(\delta)\geq\kappa\), the union of the challenged algebras is already \(\kappa\)-complete, and the literal and extension terminal payoffs coincide for increasing replies.

Proof. Partition \(\kappa\) into \(\mu\) disjoint sets \(B_i\), each of cardinality \(\kappa\), and partition each \(B_i\) into two sets \(B_i^0,B_i^1\) each of cardinality \(\kappa\). For \(j<\mu\), let \(\mathcal{P}_j\) be the partition in which the \(B_i\) for \(i\le j\) are split into their two halves and the remaining \(B_i\)'s are left intact. Let
\[
\mathcal A_j=\{X\subseteq\kappa:\ X\triangle C\text{ is bounded for some union }C\text{ of cells of }\mathcal P_j\}.
\]
This is a \(\kappa\)-complete Boolean subalgebra: complements preserve the bounded error, and the union of fewer than \(\kappa\) bounded errors is bounded. It contains all bounded and cobounded sets, and has size exactly \(\kappa\), since there are at most \(2^{|\mu|}<\kappa\) unions of partition cells and only \(\kappa\) bounded subsets of \(\kappa\). The algebras increase with \(j\). Fix a nondecreasing cofinal map from \(\delta\) into \(\mu\); the challenger plays the corresponding \(\mathcal A_j\)'s in order, irrespective of replies.

The generated \(\kappa\)-complete algebra contains \(X=\bigcup_{i<\mu}B_i^0\). But for any \(j<\mu\) choose \(i>j\); on \(B_i\) every member of \(\mathcal A_j\) has bounded or cobounded relative trace, whereas both \(X\cap B_i\) and \(B_i\setminus X\) are unbounded. Hence neither \(X\) nor its complement is in any challenged algebra. Neither can occur in the union of the judge's replies. This union cannot be an ultrafilter on the generated algebra. In contrast, a global normal measure on a measurable \(\kappa\) gives winning replies for the extension interpretation by restriction.

For the final assertion, in a successor game the last algebra and its last reply give the union. At a limit with cofinality at least \(\kappa\), every family of fewer than \(\kappa\) algebra elements appears together in some stage's algebra. Thus the union algebra is \(\kappa\)-complete and the increasing ultrafilters' union is an ultrafilter on it, and any extending ultrafilter there is identical to that union. \(\square\)

**Consequence for scope.** For the literal algebra-game hypothesis at small-cofinality lengths, Q9.7's implication is vacuous; this is not a solution of the meaningful normalization problem. At successor lengths or cofinality at least \(\kappa\) the distinction disappears. The substantive arbitrary-ordinal transfer is the extension-payoff theorem for elementary history-containing model challengers. It remains a candidate; no new result for arbitrary non-elementary or history-free p-point challengers is claimed. This audit is not an assertion that the authors intended the vacuous reading; their identification with FMZ games strongly supports the extension interpretation.

中文：区分“回复的并本身”与“在生成代数上有共同扩张”。小共尾极限下字面并版的前提原本就不可能满足：分块逐步二分，生成代数有一个跨全部块的并，但原来的每个代数都无法决定该集合。原加强稿解决的是有实质内容的 FMZ 共同扩张版（历史内含初等模型），不是把该字面空真当作新解。两种定义在后继长度或共尾数至少 \(\kappa\) 时相同。
