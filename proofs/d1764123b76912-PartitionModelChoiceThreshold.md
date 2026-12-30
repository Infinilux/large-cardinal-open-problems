# The sharp well-orderable-choice threshold for arbitrary infinite partition-support bounds

**Source and scope.** Brinda Venkataramani, *Choice principles in countable partition models*, [arXiv:2610.29752v1, Question 10.3](https://arxiv.org/html/2610.29752v1#S10), 21 October 2026. The first of the two independent questions in 10.3 asks whether for an infinite regular cardinal \(\theta<\kappa\), the permutation model with partitions of the atoms into at most \(\theta\) blocks as supports satisfies \(\mathsf{AC}_{\mathrm{WO}}\) exactly when \(\kappa<\aleph_{\theta^+}\). The answer is **yes**, in fact without requiring \(\theta\) regular. This paper proof answers that entire first clause. It does **not** claim to establish the second clause of Question 10.3 about \(\mathsf{DC}_\lambda\) for arbitrary \(\lambda\le\theta\).

This extends the author's Lemma 6.3, Corollary 6.4 and Theorems 7.3, 8.2, which establish the same threshold when \(\theta=\aleph_0\). The critical change for larger \(\theta\) is to use the common pool of singletons for *all* target blocks of size at most \(\theta\), not merely finite target blocks; otherwise redistribution of unused pieces could enlarge an infinite target block of cardinality less than \(\theta\). The latest arXiv version still states the question as open; the exact arXiv ID/title and topic searches of available literature/problem indexes found no earlier answer. No priority claim over unlocated work is made.

## 1. Model and a uniform refinement lemma

Work throughout the constructions in the ambient model \(\mathfrak U\) of ZFA + AC, with atom set \(A\) of cardinality \(\kappa\) and group \(G=\operatorname{Sym}(A)\). Fix an infinite ambient cardinal \(\theta<\kappa\). Allowed support partitions have at most \(\theta\) nonempty blocks, with
\[
 \operatorname{fix}(P)=\{\pi\in G: \pi[B]=B\text{ for every }B\in P\}.
\]
These stabilizers generate the normal filter for the model \(\mathcal V_{p,\theta}\). Finite intersections of the basic stabilizers contain the stabilizer of the common refinement, which still has at most \(\theta\) blocks, because \(\theta\) is infinite. Thus a supported object has an actual allowed partition as support. A pure ordinal and all its members are fixed by the group action. A supported set whose members are hereditarily symmetric is itself hereditarily symmetric.

**Refinement lemma.** Suppose \(D\) is a set of infinite ambient cardinals, \(|D|\le\theta\), containing the infinite cardinality of each block of an allowed partition \(P\). Then there exists an allowed refinement \(R\) of \(P\) such that for every allowed refinement \(Q\) of \(P\) whose infinite block cardinalities belong to \(D\), there is a permutation \(\pi\in\operatorname{fix}(P)\) for which \(R\) refines \(\pi Q\).

**Proof.** We construct the pieces of \(R\) over each block \(B\in P\) separately. If \(|B|\le\theta\), use all singleton pieces. For a block of cardinality \(\lambda=|B|>\theta\), put
\[
 L_B=D\cap\{\mu:\theta<\mu<\lambda\},
 \qquad E_B=\begin{cases}L_B,&\sup L_B=\lambda,\\
                         L_B\cup\{\lambda\},&\sup L_B<\lambda.
          \end{cases}
\]
The displayed cardinal \(\lambda\) belongs to \(D\) by assumption. Partition \(B\) into a pool of \(\theta\) singletons and \(\theta\) disjoint pieces of cardinality \(\mu\) for each \(\mu\in E_B\). All pieces are pairwise disjoint. The specified cardinal sum is exactly \(\lambda\): it is at most \(\theta\cdot\theta\cdot\lambda=\lambda\), and at least \(\lambda\) because either \(E_B\) contains \(\lambda\), or its cardinalities are cofinal in \(\lambda\). This uses ambient choice only. Each such local partition has at most \(\theta\) pieces; their union over the at most \(\theta\) blocks of \(P\) is the desired allowed partition \(R\).

Fix an eligible \(Q\). We show how to regroup the pieces over \(B\) into cells having exactly the individual sizes of the \(Q\)-blocks within \(B\). On \(|B|\le\theta\), the singleton partition is already finer than every such \(Q\). Consider therefore \(|B|=\lambda>\theta\). The sizes of the \(Q\)-blocks inside \(B\) have supremum \(\lambda\), since there are at most \(\theta\) of them and they partition \(B\). In particular at least one has cardinality bigger than \(\theta\).

First assign to each target block of cardinality at most \(\theta\) the required number of singleton pieces, disjointly. Their entire demand is at most \(\theta\cdot\theta=\theta\), so the pool is sufficient. No additional pieces will be assigned to these targets.

If \(\sup L_B<\lambda\), at least one target block has size \(\lambda\); otherwise all target sizes exceeding \(\theta\) would belong to \(L_B\), making their supremum below \(\lambda\). In this case give each large target block one unused piece of its size from the appropriate pool, which is possible since there are at most \(\theta\) targets total. Put every unassigned piece (including any remaining singletons) into one fixed target cell of size \(\lambda\). Its size remains \(\lambda\).

If \(\sup L_B=\lambda\), choose a strictly increasing sequence \((\mu_\xi)_{\xi<\operatorname{cf}(\lambda)}\) of members of \(L_B\) cofinal in \(\lambda\). Such a sequence exists by cofinality, and \(\operatorname{cf}(\lambda)\le|L_B|\le\theta\). Split each of the \(\theta\)-element pools of pieces of sizes \(\mu_\xi\) into two subpools of size \(\theta\). Choose one unused piece of the appropriate size for every target of size \(\nu\) with \(\theta<\nu<\lambda\), drawing from the first subpool if \(\nu=\mu_\xi\) for one of the reserved cardinalities. For every target of size \(\lambda\), assign it a distinct index \(t<\theta\) and, for each \(\xi<\operatorname{cf}(\lambda)\), assign it piece number \(t\) of the second subpool for \(\mu_\xi\). The union assigned to this target has size exactly \(\lambda\), by the same cofinal-cardinality-sum calculation, and these unions are pairwise disjoint.

Finally distribute the unused pieces of each size \(\mu\in E_B=L_B\) to one large target whose size \(\nu\) is at least \(\mu\). Such a target exists, since the target sizes have supremum \(\lambda>\mu>\theta\). Assign any remaining singletons to one large target. Every receiving target of size \(\nu>\theta\) gains at most \(\theta\) pieces, each of cardinality at most \(\nu\), so its cardinality stays \(\nu\). No small target receives leftovers. This step includes the possibility of no target of size \(\lambda\).

We now have a coarsening of \(R\) within each \(B\), with its cells in bijection with the \(Q\)-blocks in \(B\) and with matching cardinalities. Choose bijections from each original \(Q\)-block onto its assigned cell, and combine them across all blocks \(B\in P\). Their union is a permutation \(\pi\) preserving every block of \(P\), and the coarsening equals \(\pi Q\). This proves the lemma. ∎

## 2. Positive side of the threshold

Suppose \(\kappa<\aleph_{\theta^+}\). There are at most \(\theta\) infinite cardinals at most \(\kappa\): writing the infinite cardinal \(\kappa=\aleph_\delta\), we have \(\delta<\theta^+\), so \(|\delta+1|\le\theta\). Thus the set \(D\) of *all* infinite cardinals at most \(\kappa\) is eligible for the refinement lemma. It follows that for any allowed partition \(P\) one may choose a single allowed refinement \(R\) which, after suitable \(\operatorname{fix}(P)\)-conjugation, refines **every** allowed refinement \(Q\) of \(P\).

Now take an arbitrary internally well-orderable family \(W\in\mathcal V_{p,\theta}\) of nonempty sets. A partition support \(P\) for an internal ordinal enumeration of \(W\) fixes each member \(X\in W\) setwise (ordinals are pure). Choose the uniform \(R\) just proved. For each \(X\in W\) take an element \(x\in X\) and a partition support \(Q\) for \(x\); refine with \(P\) if necessary. Choose \(\pi\in\operatorname{fix}(P)\) with \(R\) refining \(\pi Q\). Since \(X\) is fixed by \(\pi\) setwise, \(y=\pi x\in X\), and \(R\) supports \(y\): its stabilizer is contained in \(\operatorname{fix}(\pi Q)=\pi\operatorname{fix}(Q)\pi^{-1}\), which fixes \(\pi x\). Thus each member of \(W\) contains at least one \(R\)-supported element.

In the ambient AC universe select one such \(y_X\) for each \(X\in W\). The choice function \(X\mapsto y_X\) is supported by \(R\), because its stabilizer fixes each \(X\) (\(R\) refines \(P\)) and each \(y_X\). Its graph consists of pairs of hereditarily symmetric elements, so the choice function is hereditarily symmetric and belongs to \(\mathcal V_{p,\theta}\). This proves \(\mathsf{AC}_{\mathrm{WO}}\) in that model.

## 3. Negative side of the threshold

Suppose instead \(\kappa\ge\aleph_{\theta^+}\). For each \(\gamma<\theta^+\), let
\[
 S_\gamma=\{X\subseteq A: |X|^{\mathfrak U}=\aleph_\gamma\}.
\]
These are nonempty, and every member \(X\) of any \(S_\gamma\) is hereditarily symmetric (use the partition of \(A\) into \(X\) and its complement, omitting empty pieces). Each \(S_\gamma\) is invariant under all atom permutations, since ambient cardinality is preserved. Hence the ordinal-indexed family \((S_\gamma)_{\gamma<\theta^+}\) belongs to the permutation model. The ordinal \(\theta^+\) is unchanged as a pure ordinal, and remains a cardinal in the permutation model since a bijection between pure ordinals is itself pure.

For any allowed partition \(P\), there are at most \(\theta\) distinct ambient cardinalities of unions of its blocks. Indeed let \(T=\{|B|: B\in P\}\), a well-ordered set of cardinals of size at most \(\theta\). Unions of blocks of total size at most \(\theta\) contribute at most \(\theta\) possible cardinalities. For a union of size greater than \(\theta\), its cardinality is the supremum of the sizes of its constituent blocks: the number of blocks is at most \(\theta\), and ambient infinite cardinal arithmetic gives the upper bound \(\max(\theta,\sup T')\) for the sum over their sizes \(T'\subseteq T\); the lower bound is \(\sup T'\). Suprema of arbitrary subsets of \(T\) are suprema of their downward closures in the well-order \(T\), which are initial segments of \(T\). There are at most \(\theta\) such cuts, since the order type of \(T\) has cardinality at most \(\theta\). Thus the total number of possible cardinalities is at most \(\theta\).

Were there an internal choice function \(\gamma\mapsto X_\gamma\in S_\gamma\), let \(P\) be a partition supporting it. Every element of \(\operatorname{fix}(P)\) fixes each ordinal index and hence fixes each \(X_\gamma\) setwise. Such a subset of atoms is a union of blocks of \(P\): if a block met both the subset and its complement, a transposition of two such atoms within it would belong to \(\operatorname{fix}(P)\) and move the subset. But then the successive \(X_\gamma\)'s realize the distinct \(\theta^+\) ambient cardinalities \(\aleph_\gamma\), contradicting the bound of \(\theta\) just established. Therefore there is no internal choice function on this well-orderable family.

Combining both sides proves for every infinite \(\theta<\kappa\), in the actual partition model,
\[
 \boxed{\mathcal V_{p,\theta}\models\mathsf{AC}_{\mathrm{WO}}
     \quad\Longleftrightarrow\quad \kappa<\aleph_{\theta^+}.}
\]
This is the full first clause of the source's Question 10.3, including all regular \(\theta\) demanded there. No regularity is needed in the proof. The independent question about transfinite dependent choice and any transfer to pure ZF are left unasserted; this is a paper proof with no Lean verification claimed.
