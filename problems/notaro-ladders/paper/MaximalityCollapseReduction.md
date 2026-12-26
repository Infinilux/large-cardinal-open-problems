# Reduction of sigma-closed destruction to the canonical collapse

**Status: paper proof of a reduction, not a solution of Notaro's full indestructibility question.**

Sources: [A solution to Ditor's problem, Q5](https://arxiv.org/pdf/2606.28844#page=23), and [On maximal ladders, Theorem 2.9 and Q3](https://arxiv.org/pdf/2604.06031#page=7). The earlier Q3 and later Q5 ask whether every maximal 3-ladder remains maximal after every sigma-closed forcing. For a 3-ladder of maximum possible ground cardinality aleph_2, Ditor's proper-ideal bound already makes preservation under forcings preserving aleph_2 immediate. The remaining collapse case can be isolated exactly.

## Theorem

Let n>1 and L be a ground-model maximal n-ladder. Suppose some sigma-closed forcing Q destroys the maximality of L in a generic extension. Then the canonical sigma-closed collapse Coll(omega_1, |L|) already destroys its maximality. In particular:

1. Every maximal n-ladder of cardinality aleph_1 is indestructible by sigma-closed forcing.
2. For maximal 3-ladders, the full question reduces to whether Coll(omega_1, omega_2) destroys a maximal 3-ladder of cardinality aleph_2.

Here Coll(omega_1, |L|) denotes a countably closed forcing adding a surjection omega_1 → the ground-model |L|, and does not add countable sequences of ground-model elements. For |L|=aleph_1 take the trivial forcing instead; the argument works without a collapse.

## Proof

By Notaro's Theorem 2.9 (the maximality characterization), there is a condition q_* in Q and a name C such that q_* forces C to be a cofinal meet-subsemilattice of L and an (n−1)-ladder in its induced ordering. Restrict Q below q_*.

For each a∈L define D_a to be the set of conditions q such that there exists y∈L with a≤y, q forcing y∈C, and q deciding the finite set C∩↓y. Each D_a is dense: first use forced cofinality to choose such a y and decide it, then decide all elements of the finite principal ideal ↓y. This is the same finite-decision dense set used in the proof of [Notaro's Theorem 3.2](https://arxiv.org/pdf/2604.06031#page=8).

Work now in the canonical collapse extension W of V. In W enumerate L as ⟨a_ξ:ξ<omega_1⟩. We recursively build a decreasing sequence of **ground-model conditions** q_ξ in the ground-model forcing Q, with q_ξ∈D_(a_ξ).

At successor stages use ground-model density. At a nonzero limit ξ<omega_1, the entire preceding countable sequence of q_η belongs to V: the collapse is sigma-closed and therefore adds no countable sequences of elements of the ground-model set Q. Ground-model sigma-closure of Q gives a lower bound that belongs to V. Refine it into D_(a_ξ), again using ground-model density. This is why we do not need the claim that arbitrary closure properties of Q at longer lengths survive forcing. All forcing-relations used in the recursion are the original ground-model forcing relations, viewed as ground-model sets.

Now in W set

    C' = {x∈L : q_ξ forces in V that x∈C for some ξ<omega_1}.

It is cofinal by the choice of the dense sets. It is closed under meet: if x,y are admitted by two q's, the later q forces both to be in C and hence also their meet.

Fix x∈C'. Since the enumeration includes x itself, some q_ξ∈D_x chooses a y≥x and decides C∩↓y. Refine to a later q_η also forcing x∈C (take an index at least as large as the two indices). The finite set C∩↓x is now completely decided. That decision equals C'∩↓x: every positive decision at q_η enters C'; every negative decision forbids a positive decision at any other member of the descending sequence. Thus the induced lower-cover relation below x in C' is exactly the one forced below x in C, a fact determined by the finite ideal ↓x. In particular at most n−1 of those elements are lower covers. Lower finiteness is inherited from L, and the cofinal meet-subsemilattice C' is a lattice in the induced order, as explained in Notaro's Remark 2.10.

Therefore W contains the cofinal meet-subsemilattice of L witnessing nonmaximality. The same maximality characterization shows L is nonmaximal there. This proves the main implication.

If |L|=aleph_1, repeat the argument in V with a ground-model enumeration of L of length omega_1 and no collapse; the witness C' would already be in V, contradicting maximality. Ditor's theorem rules out countable maximal n-ladders for n>1.

For n=3 every maximal ladder has size either aleph_1 or aleph_2. The aleph_1 case is now disposed of. The canonical collapse is itself sigma-closed, so the original full question is equivalent to indestructibility of the aleph_2-sized maximal 3-ladders under that one forcing.

## Remaining gap

One still has to rule out a new cofinal meet-subsemilattice which is a 2-ladder after Coll(omega_1,omega_2), or construct one for some ground 3-ladder of size aleph_2. Neither is proved above. The reduction does not implicitly assume that projected filters are non-meager; this is exactly the other sufficient condition established by Proposition 5.1 in the later paper.

中文：若任意可数闭强迫能破坏一个极大 n-ladder，先用标准坍缩把其基数变为 ℵ1，再在坍缩扩张内沿 ω1 构造原强迫的递减条件列，即可抽取共尾的 (n−1)-ladder。可数极限时，条件序列属于原模型，所以可用原强迫的可数闭性。ℵ1 大小的极大梯子因此不会被可数闭强迫破坏；一般 3-ladder 的问题只剩 ℵ2 大小且标准坍缩的情形。
