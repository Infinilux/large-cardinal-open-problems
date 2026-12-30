# Continuous point–closed-set separation in zero-dimensional spaces

Source: Yang–Wu, [Axioms of Continuous Separation](https://arxiv.org/abs/2608.13086), PDF v2 Problem 9.2, the problem asking whether the rationals Q and irrationals P are CT₃ (HTML v2 Problem 9.51). We answer both affirmatively in a common theorem.

Write Cld(X) for nonempty closed subsets with the Vietoris topology, whose subbasic open sets are U⁺={F:F⊂U} and U⁻={F:F∩U≠∅}, for open U⊂X. In the point–closed-set separation domain T₃(X)={(x,F):F∈Cld(X), x∉F}, a CT₃-map assigns a pair (A,B) of nonempty closed subsets continuously so that x∉A, F∩B=∅, A∪B=X.

**Theorem.** Every second-countable zero-dimensional T₁ space is CT₃.

Choose a countable clopen base (C_n). On T₃(X) put
    O_n={(x,F):x∈C_n and F⊂X\C_n}.
This is clopen in the domain: x∈C_n is clopen, and F⊂X\C_n is the Vietoris upper-open condition for X\C_n, whose complement is the lower-open condition F∩C_n≠∅. The O_n cover the domain, for X\F is an open neighborhood of x and a clopen base element containing x can be chosen inside it. Disjointify by D_n=O_n\∪_{k<n}O_k; these are again clopen and partition T₃(X).

On D_n define (A,B)=(X\C_n,C_n). Both are nonempty because x∈C_n and the nonempty F lies in its complement. They are closed, their union is X, x lies outside A, and F avoids B. The map is continuous because it is constant on each open part of the partition. This proves the theorem.

Both Q and P are second-countable T₁ subspaces of R. Each has a clopen interval base obtained by using endpoints in the complementary dense set. Hence both are CT₃. More generally every subspace of R with empty interior is zero-dimensional by the same interval-base argument. Thus the dense subspace question is also affirmative for dense subspaces with empty interior, but the general question is not settled here.

**Extension to ultrametric spaces.** For each positive integer n partition an ultrametric space by open balls of radius 2^{-n}; distinct balls at a fixed radius are disjoint and all are clopen. For each ball C form O(C) as above, and let O_n be their union. This union is clopen: at each point x the ball C containing x is uniquely determined and locally constant, and the complement of F⊂X\C is open. The O_n cover the domain because F is closed. For the first admissible n, choose the ball C containing x and set (A,B)=(X\C,C). Each choice region is open, so the same result holds without a countability restriction on the cardinality of the ultrametric space.

Status: complete independent affirmative answer to the Q/P question; related dense-subspace question only partial. Prior-answer searches did not establish a matching prior proof; external review pending.
