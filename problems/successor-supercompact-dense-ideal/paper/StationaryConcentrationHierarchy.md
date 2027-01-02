# A stationary hierarchy of partially supercompact points in the dense-ideal model

**Status (2027-01-02):** candidate paper-proof supplement to [TransfiniteDegreePreservation.md](TransfiniteDegreePreservation.md) and [PaperProof.md](PaperProof.md). The local lifting and short-tail master lemmas of those notes remain dependencies awaiting independent checking. This is not another solution count for Benhamou–Weltsch Q3.23. No Lean or external review is claimed.

## The strengthened theorem

Assume there is a huge cardinal. The same Eskew–Hayut forcing from the cited notes gives an extension \(W\) in which its huge height \(\theta\) remains inaccessible. Write \(K=V_\theta^W\). In \(K\), every successor of a regular infinite cardinal carries a normal dense ideal. Moreover:

1. Externally in \(W\), the cardinals \(\delta<\theta\) that are \(\lambda\)-supercompact in \(K\) for every cardinal \(\delta\leq\lambda<\delta^{+\delta}\) form a stationary subset of \(\theta\). In particular there are unboundedly many such cardinals in the single model \(K\).
2. There are stationary many such \(\delta\) for which, at every degree \(\lambda\) in this range, there is a normal fine \(\delta\)-complete measure on \(P_\delta(\lambda)\) concentrating on \(x\) such that \(x\cap\delta\) is an earlier cardinal with all these partial supercompactness properties.
3. The concentration can be iterated: for every ordinal \(\alpha<\theta\), stationary many \(\delta\) meet the \(\alpha\)-th level of the concentration hierarchy defined below; stationary many \(\delta\) meet *all* levels \(\alpha<\delta\). These same statements about individual cardinals and measures hold in \(K\), with unboundedly many witnesses for each set ordinal of \(K\).

The hierarchy is about the existence of measures concentrating on cardinals with prescribed properties. It is not a claim about Mitchell-order comparisons of the measures themselves.

## 1. The preservation points and their uniform marked reflection

Let \(U\) be the normal measure on the ground huge \(\theta\) obtained from a huge embedding. Fix the set \(A\subseteq\theta\) used by Eskew–Hayut (EH), [Dense Ideals, arXiv:2410.14359v1, Theorem 56 and the two paragraphs immediately before it](https://arxiv.org/html/2410.14359v1#S6). We use their stated reflection fact: for every ground \(B\subseteq\theta\), for \(U\)-almost every \(\delta<\theta\) there is an almost-huge embedding \(i:V\to N\) of critical point \(\delta\) and target \(i(\delta)=\theta\) with \(i(B\cap\delta)=B\). Its target is closed under sequences of length less than \(\theta\).

Let \(\langle\kappa_\xi:\xi<\theta\rangle\) be EH's increasing continuous enumeration of the closure of \(A\). The set of its fixed points is a club in \(\theta\). Let \(S_0\) be the set of inaccessible fixed points \(\delta<\theta\) admitting an above embedding with \(i(A\cap\delta)=A\). This is a member of \(U\), using the reflection fact, the club of fixed points and the concentration of a normal measure on inaccessibles.

For a ground set \(S\subseteq S_0\) in \(U\), define \(R(S)\) to be the set of \(\delta\in S\) admitting **one** above embedding \(i\) satisfying both
\[
i(A\cap\delta)=A,\qquad i(S\cap\delta)=S.
\]
Here \(R(S)\in U\). To see this without attempting to combine two unrelated embeddings, encode \(A\) and \(S\) by one subset of \(\theta\), using disjoint tags \(2\cdot\xi\) and \(2\cdot\xi+1\) (ordinal multiplication on the left). For inaccessible \(\delta\) these tags preserve restriction at \(\delta\); the same holds at \(\theta\). Apply EH's marked reflection to that single code and then intersect the set of witnesses with \(S\). Elementarity decodes both equalities. In particular the marked embedding still has exactly the hypotheses of the short-tail lift in the preceding notes.

## 2. What one reflected ground set gives in the actual extension

Fix the full EH generic \(H\), and put \(W=V[H]\). The construction is the same for all points and all marks in this section; do not choose a new original forcing extension as the point or mark changes.

By [TransfiniteDegreePreservation.md, §§1–4](TransfiniteDegreePreservation.md), every \(\delta\in S_0\) has in \(W\), for each cardinal \(\delta\leq\lambda<\delta^{+\delta}\), a normal fine \(\delta\)-complete measure \(F\) on \(P_\delta(\lambda)\). For clarity, that proof applies uniformly because every such \(\delta\) is an inaccessible enumeration fixed point and has the requisite almost-huge embedding respecting \(A\). There is no extra selection requirement on \(\delta\). For each requested degree it lifts through fewer than \(\delta\) tail blocks, derives the measure from the seed \(e[\lambda]\), and pulls the *actual measure* back to \(W\) by distributivity. The construction does not assert a lift through \(\delta\) blocks.

Now take a ground set \(S\in U\) contained in \(S_0\), and \(\delta\in R(S)\). Use the particular marked embedding of §1 in that proof. As the final \(e\) is a lift of \(i\), it still satisfies \(e(S\cap\delta)=S\). All other steps of the earlier proof are unchanged. Set
\[
Z_{\delta,\lambda,S}
 =\{x\in P_\delta(\lambda): x\cap\delta\in S\cap\delta\}.
\]
This set is in the relevant source cut (the source stability established in the preceding note gives the same \(P_\delta(\lambda)\) and its powerset there as in \(W\)). In the final target,
\[
e[\lambda]\cap e(\delta)=\delta.
\]
Indeed, \(\lambda\geq\delta\), every ordinal below \(\delta\) is fixed, and images of ordinals at least \(\delta\) are at least \(e(\delta)\). Since \(\delta\in S=e(S\cap\delta)\), the seed \(e[\lambda]\) lies in \(e(Z_{\delta,\lambda,S})\). Hence \(Z_{\delta,\lambda,S}\in F\), where \(F\) is the measure obtained and pulled back by the earlier construction. All sets and measures used to witness this assertion have rank less than \(\theta\) in \(W\). In particular \(Z_{\delta,\lambda,S}\) depends only on \(S\cap\delta\), which belongs to \(K\); the full unbounded set \(S\subseteq\theta\) need not belong to \(K\).

Finally, \(\theta\)-cc of EH's original forcing preserves stationarity of every ground member of \(U\). So \(S_0\) and \(R(S_0)\) stay stationary in \(\theta\) in \(W\), proving assertions 1–2.

## 3. An internally definable concentration hierarchy

In \(K\), call a cardinal \(d\) *base-good* if it is an uncountable regular cardinal and is \(\lambda\)-supercompact for every cardinal \(d\leq\lambda<d^{+d}\). For a cutoff \(\tau<\theta\) in \(K\), define by ordinary set recursion in \(K\) the sequence of subsets of \(\tau+1\):
- \(P_0^\tau\) is the set of base-good cardinals at most \(\tau\).
- \(P_{\alpha+1}^\tau\) consists of the \(d\in P_\alpha^\tau\) such that for every cardinal \(d\leq\lambda<d^{+d}\) there is a normal fine \(d\)-complete measure \(F\) on \(P_d(\lambda)\) with
\[
\{x\in P_d(\lambda):x\cap d\in P_\alpha^\tau\cap d\}\in F.
\]
- At a limit \(\beta\), set \(P_\beta^\tau=\bigcap_{\alpha<\beta}P_\alpha^\tau\).

For every ordinal length in \(K\), this is a set recursion on a fixed set \(\tau+1\), using Separation and Replacement. The stages are coherent as the cutoff grows: prove this by induction on the stage, since the extra concentration test for \(d\) examines only earlier cardinals below \(d\), and base-goodness itself is independent of the cutoff. Thus we can write \(P_\alpha(d)\) for \(d\in P_\alpha^d\). No class-recursion axiom is required. Inaccessibility of \(\theta\) in \(W\) ensures that all relevant degrees for \(d<\theta\), their power sets and their measure witnesses are below \(\theta\); the corresponding base and measure properties are the same in \(K\) and \(W\). The definition does not refer to the ground \(U\), the original generic, or the ground sets \(S\).

Back in \(V\), recursively define \(S_\alpha\) for \(\alpha<\theta\), beginning with §1's \(S_0\), by
\[
S_{\alpha+1}=R(S_\alpha),\qquad
S_\beta=\bigcap_{\alpha<\beta}S_\alpha\quad(0<\beta<\theta\text{ limit}).
\]
All these sets belong to \(U\): at successors use the one-mark-pair reflection of §1; at limits use \(\theta\)-completeness. The recursion is set-sized in the ground universe. It is legitimate to use the first-order large-cardinal characterization of almost-huge embeddings by measures to define \(R\).

We claim, simultaneously in the one \(W\), that
\[
\delta\in S_\alpha\quad\Longrightarrow\quad K\models P_\alpha(\delta)
\qquad(\alpha<\theta).
\]
At zero we proved this in §2. At limits the conclusion follows from the induction hypothesis and the exact definition. At a successor, \(\delta\in R(S_\alpha)\subseteq S_\alpha\), so the induction hypothesis gives membership at the previous level. For each admissible degree, §2 yields an actual measure \(F\in K\) concentrating on \(S_\alpha\cap\delta\). The induction hypothesis applied to all elements of that set and cutoff coherence imply
\(S_\alpha\cap\delta\subseteq P_\alpha^\delta\cap\delta\).
Upward closure of \(F\) in \(K\) gives the required measure concentration at level \(\alpha+1\). This completes the induction. Since each \(S_\alpha\) remains stationary, so does the set of points satisfying that level.

For the final assertion take the normal diagonal intersection \(S_*=\{\delta\in S_0:\forall\alpha<\delta\ (\delta\in S_\alpha)\}\) in the ground. Normality gives \(S_*\in U\), so this set is stationary in \(W\) as well. Each \(\delta\in S_*\) satisfies every level \(\alpha<\delta\) by the same induction, hence also \(P_\delta(\delta)\) (the ordinal \(\delta\) is a limit). In particular, in \(K\) there is a proper class of cardinals whose concentration levels include their own ordinal index.

## 4. Scope and provenance

EH's Theorem 56 already preserves stationary many measurable cardinals and states that stronger preservation is worth exploring. Its marked reflection and chain condition do all the ground stationary-set work here. The new contribution is to track the mark through the candidate short transfinite lift and observe its effect on the actual normal fine seed measures at every degree, followed by the set-recursive concentration iteration. It is an extension of the earlier candidate, not a separate independently established forcing machinery. No boundary degree \(d^{+d}\), full supercompactness, or genuine long Mitchell order is asserted. In particular the iteration above is an iteration of **concentration properties**, not a construction of one coherent extender or one common measure for all degrees.

Source checked: EH arXiv version and Theorem 56; repository's earlier paper and transfinite proof; targeted search for stationary-many supercompact-degree preservation in this dense-ideal model. No exact matching prior proof was found in that limited search, but priority and proof correctness have not been independently certified.

中文摘要：在同一个稠密理想模型中，把先前候选的“一个低于 \(\delta^{+\delta}\) 全范围超紧的 \(\delta\)”加强到外部平稳多、内部真类无界多。将原 almost-huge 反射中的标记集一并保留，所得实际正规细测度集中在此前满足所需性质的基数上；这一集中性质可逐层迭代，且平稳多的 \(\delta\) 同时达到每个 \(\alpha<\delta\) 的层级。不声称 Mitchell 序长度、完整超紧或边界超紧。依赖先前未独审的主条件候选。
