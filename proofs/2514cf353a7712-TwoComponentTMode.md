# Two components already make the ε-free t-mode nonregular

**Source:** Ramanujan, [Blackboards on Trees: Cooperating Distributed Bottom-up Tree Automata and the Synchronising Power of Block Modes](https://arxiv.org/html/2612.32231v1#S6), arXiv:2612.32231v1, Problem 6.1. The open question asks whether L_t strictly contains REC for the present node-consuming common-state model, even with two components. We prove it does.

Use ranked input alphabet {z:0, g:1, f:2}, states q_0,q_1,F,P, and sole accepting state F. The two components have the following rules, and no others:
```
A: z → q_0 ;  g(q_1) → q_0 ;  f(q_0,q_1) → F .
B:            g(q_0) → q_1 ;  f(q_0,q_1) → P .
```
There are five rules total, each consumes one input node; there are no state-to-state rules. The state P is nonaccepting with no further rules reading it.

Consider the regular family of inputs f(g^{2n}(z),g^{2m+1}(z)), for nonnegative n,m. In t-mode every block continues until the current component is stuck, exactly as in the paper's Lemma 3.5. Initially only A can move. It must process both z leaves, giving q_0 in each active branch; if a branch has length zero it is now finished. In any still active branch with state q_0 the next g requires B, and with q_1 the next g requires A. Before the root becomes applicable, each nonempty block therefore processes exactly one unary node on every currently unfinished branch: after this step on a branch its state is switched and no further g is enabled in that same component there, while any unprocessed unfinished branch keeps the component enabled. Thus the blocks alternate B,A,B,A,... as long as a branch remains unfinished. A finished branch simply waits.

The left branch finishes in state q_0 and the right in q_1, since their lengths have opposite parity. As soon as both are finished, the root is enabled in *both* components. Crucially the component that took the final unary step is not stuck: it must process the root before a t-block can terminate. It cannot choose to hand the root over to the other component. This is the additional feature absent from the paper's unsuccessful equal-length attempt. If the longer branch is left, its final unary step is in A, so the root is forced to become F. If the longer branch is right, its final unary step is in B, so the root is forced to become P. The cases are exhaustive because the lengths have opposite parity; the degenerate n=0 case also obeys the same rule.

It follows that on this regular family the t-mode language is exactly
```
{ f(g^{2n}(z),g^{2m+1}(z)) : n>m }.
```
If the whole language were REC, a deterministic bottom-up finite tree automaton would recognize it. Among the infinitely many left chains g^{2n}(z), take n_1<n_2 with the same state at their root. Put the fixed right child g^{2n_1+1}(z) alongside either left child. The finite automaton would have identical acceptance on both full trees, whereas the CDTA rejects the first (n_1≤n_1) and accepts the second (n_2>n_1). Contradiction. Thus a two-component ε-free CDTA in t-mode recognizes a nonregular language. Proposition 5.5 already gives REC⊂L_t(2), so this inclusion is strict, proving Problem 6.1 including the two-component case.

## Relation to earlier models and audit

The earlier result in [12] of the source, *On the Power of Distributed Bottom-up Tree Automata* (2011), gives t-mode nonregularity in a different model using state-to-state rewrites and three components; it does not settle the present model, as the new paper explicitly explains in §1. Here all transitions consume nodes, all states are common, and the final root's simultaneously enabled alternatives force a completion-order test with two components. Actual WRS paper and answer indexes, TR, Transoperability, IIS, Project Diderot, math.distributed, aiXiv, ordinary author and exact problem searches on 2026-12-27 did not disclose a solution in the present semantics. The paper's schedule lemma and older model result are credited; this is a candidate paper proof pending external review. Problem 6.2 and the other model comparisons remain open here.