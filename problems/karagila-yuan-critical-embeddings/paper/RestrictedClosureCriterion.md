# A sufficient closure criterion for a lifted symmetric target

**Status:** conditional result relevant to Question 4.3, not a general solution. Source: Karagila–Yuan, *Critical embeddings*, §2.2 and Question 4.3, https://arxiv.org/pdf/2401.02951v2.

Suppose a ground-model elementary embedding j:V→M in ZFC lifts by the hypotheses of the simplified symmetric lifting theorem. Write W for the source symmetric extension inside V[G], and N for the target symmetric extension inside M[G×H], where the tail generic H belongs to V. Let λ be an ordinal such that:

1. M is closed in V under λ-indexed sequences of its elements;
2. the ground forcing P adds no λ-indexed sequences of ordinals;
3. in M, the target normal filter j(F) is closed under intersections indexed by λ (or shorter lengths).

Assume j and the name classes in question are definable from ground parameters, as in the normal measure ultrapower construction. Then N is λ-closed in W.

**Proof.** Let s:λ→N be in W. In the full forcing extension V[G], which satisfies AC, choose for each i<λ an M-hereditarily symmetric name t_i for s(i) evaluated at G×H. One can do this with a uniform rank bound θ, by taking least ranks of possible names and bounding them over the set of indices. The class of M-names at such a bound is a ground set. Fix its ground well-order; by choosing the least suitable name of bounded rank, the sequence of choices is coded by a λ-indexed sequence of ordinals. By assumption 2 the code is in V, so (t_i:i<λ) is in V; by assumption 1 it is in M. Inside M take the intersection of the stabilizers in j(F) of the t_i. By assumption 3 this intersection belongs to j(F), and fixes the canonical name for the entire sequence. Every subname in that sequence construction is hereditarily symmetric. The sequence name therefore belongs to the target HS class and evaluates to s. Thus s∈N.

The hypotheses explicitly concern the full forcing extension and the target filter. In particular a uniform finite-block support filter need not be countably complete: the construction for Q4.1 deliberately uses that failure. The argument does not give a criterion covering situations where P adds λ-sequences or where the target subgroup filter lacks this completeness. It is a restricted sufficient condition, not a complete answer to the source's request for an easy general lifting criterion.


**Strengthened criterion:** [RelativeTailClosureCriterion.md](RelativeTailClosureCriterion.md) establishes an exact equivalence in the split-product case under source covering, without requiring full-target filter completeness or preservation of λ-sequences. This supersedes the earlier sufficient criterion in that scope; general arbitrary lifts remain open.
