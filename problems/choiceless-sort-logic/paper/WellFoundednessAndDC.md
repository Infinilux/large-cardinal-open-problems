# Dependent Choice is necessary and sufficient to express well-foundedness in L_{ω₁ω₁}

**Candidate complete answer to the second explicit question of Duncan–Karagila–Osinski, [Question 3.3](https://arxiv.org/html/2612.26418v1#S3), *Characterising large cardinals via compactness in ZF*, arXiv:2612.26418v1 (16 December 2026).** The authors ask for a relative consistency result where DC fails and genuine well-foundedness is not expressible in L_{ω₁ω₁}. We prove the stronger direct ZF theorem
    DC holds iff a single L_{ω₁ω₁} sentence defines well-foundedness for binary relations.
In particular every model of ZF+¬DC supplies the requested example. The first and third parts of Question 3.3 concern large-cardinal compactness and are not answered by this argument.

Throughout, a relation E is well-founded when every nonempty subset of its domain contains an E-minimal member. This is not the same as the absence of a descending countable sequence without DC. We use the original paper's convention that quantifier blocks of length less than ω₁ are well-orderable countable blocks.

## 1. Two trees for an arbitrary formula

Work in ZF+¬DC. There is a nonempty set X with a serial relation R and a prescribed x₀ in X for which no sequence (x_n)_{n<ω} starting at x₀ has x_n R x_{n+1} for all n. This is the failure of the usual (specified start) version of dependent choice.

Let λ=ω₁. For any candidate sentence φ let δ be its syntactic rank, defined recursively: atoms have rank zero; Boolean nodes have rank sup{q(ψ)+1: ψ is an immediate subformula}; a quantifier block has rank q(matrix)+1 (ordinal successor). Put θ=λ·(δ+1), and for η≤δ set t_η=λ·η.

Let P_θ be the set of finite strings of pairs (r,m), where m<λ, θ>r₀>⋯>r_{n−1}, including the empty string. Define the good tree G with universe P_θ, root the empty string, edge E(u,v) meaning u is obtained by appending one pair to v, and label θ for the root and the last r otherwise. Its relation E is well-founded, since along each child step the ordinal label strictly decreases.

Let S be the set of all nonempty finite R-paths starting from x₀. Define the bad tree B with universe the disjoint tagged sets
    {(0,s):s∈S} ∪ {(1,s,p):s∈S, p∈P_θ minus the empty string}.
Its root is (0,(x₀)). The parent of a longer (0,s) deletes the last R-entry. The parent of (1,s,p) deletes the last pair of p, with (0,s) as the parent when p has length one. Again E means immediate child-parent. Label each (0,s) by a formal ∞ larger than all ordinal labels; label (1,s,p) by the last rank in p. Thus each bad node has bad children and also λ distinct good children of every ordinal label r<θ. Every good node, in either tree, has λ distinct children of each smaller ordinal label; multiplicity is the final m. Both trees are sets, and their unique-root path descriptions give every node a finite, explicitly determined ancestor chain.

B is not well-founded, since its nonempty subset of bad nodes has no E-minimal element, by seriality of R. Yet B contains no countably infinite E-descending chain: a chain that remains bad would concatenate finite extensions to produce a forbidden R-chain from x₀, and one that enters a good node remains good thereafter and would give an infinite descending ordinal chain. This is the crucial use of failure of DC.

## 2. The countable forest rank device

Every well-orderable countable set H of nodes in either tree has a well-founded induced relation. Otherwise a nonempty subset without E-minimal member would produce a descending sequence by recursively taking the member with least enumeration index among the possible children, starting at the least index in that subset. This uses ordinary functional recursion on ω, not DC.

Given an enumeration well-order of H (order type at most ω suffices), remove at each successive ordinal stage the enumeration-least E-minimal node among those still present. This is a legitimate deterministic transfinite recursion because the induced relation is well-founded on every nonempty remainder. It exhausts H before λ: otherwise the distinct removals inject λ into a countable set, contrary to the definition of ω₁. Denote by h(v)<λ the stage at which v is removed. On every parent-child edge internal to H the child has smaller h than the parent, since a parent could not be removed while its child remained. No regularity of ω₁, and no choice of a family of enumerations, has been assumed.

## 3. Countable back-and-forth on the two trees

For η≤δ define I_η as the partial isomorphisms f between countable ancestor-closed subsets of G and B containing their respective roots, such that each matched pair has either identical ordinal labels or both labels at least t_η (∞ is allowed in the second clause). The root-only map is in I_δ. The invariants are nested downward with η.

**Extension lemma.** Let ε<η≤δ and f∈I_η. For every countable tuple of nodes on either side, f extends to a map in I_ε incorporating the tuple.

We prove the assertion for a tuple from the domain side; the other direction uses the inverse. Add those nodes and all their finite ancestor chains, obtaining D⁺ from the old domain D. This remains countable in ZF: choose an enumeration of the tuple indices and one of the old countable D, and use the explicit finite ancestor lists to enumerate the new union by a subset of ω×ω. Repeated values can be assigned their least enumeration index. Only finitely many separate enumeration choices are required, valid in ZF.

Every new node has a unique nearest ancestor a in D, because D is ancestor-closed and contains the root. The new nodes with the same nearest old ancestor form a forest below it. Assign labels to their desired target images as follows.

* If a and its old image have equal ordinal labels, copy the source label of every new node attached below that ancestor exactly. All descendants of an ordinal-labelled node are good and each downward step strictly lowers rank.
* Otherwise the matched ancestor labels are both at least t_η. Classify the new nodes below such ancestors as low if their ordinal label is <t_ε, and high otherwise (including bad nodes). A low node and its descendants must be good and low. Copy every low label exactly. On the countable forest H consisting of all high new nodes under these unequal old ancestors, apply the preceding deletion-rank device. Assign to each high node v the target label t_ε+h(v). These assigned labels satisfy
      t_ε ≤ t_ε+h(v) < t_ε+λ ≤ t_η,
  since ε<η and h(v)<λ. This makes them strictly below the old unequal parent label if ordinal, and within the allowed label bound <θ if that parent is bad. For adjacent new high nodes the assigned ranks strictly decrease from parent to child, by the removal order. A high parent and a low child also strictly decrease, and a low parent with a high child is impossible.

In this way, below any old parent every new desired ordinal label is valid for the target tree at the specified edge. Realize the assigned labels by processing nodes in increasing finite distance from the root and, for each depth, in the fixed enumeration order. For the already mapped parent and the assigned rank r, take the child with least unused multiplicity m<λ of that rank. Such a child always exists, since only countably many old and new image nodes can have been used and λ is uncountable. Always choose good children, even beneath bad parents, where every rank below θ is available. These explicit choices define a set map by recursion and Replacement.

The resulting map is injective and its image ancestor-closed. Edges are preserved by construction. There are no unintended edges between images, because each non-root node has a unique parent within its ancestor-closed subset and that parent was already mapped. Old pairs still satisfy the weaker threshold; new pairs either have exact ordinal labels or both at least t_ε. This gives I_ε as required.

## 4. Infinitary formula induction

If f∈I_η and matched assignments of free variables lie in its domain and image, formulas of syntactic rank at most η have the same truth values on those assignments, as long as we work within the subformulas of φ. Prove by formula induction. Atomic formulas agree by isomorphism of the induced relations and equality. For Boolean operations each immediate subformula has smaller rank and the same map satisfies its weaker invariant; transfer truth of all constituents separately. For an existential quantifier block, take any witnessing tuple. Its index set is well-orderable countable by the syntax. Extend with the lemma at the rank ε of the matrix, which is strictly below the rank of the block and hence below η. The induction hypothesis transfers the matrix truth to the matched tuple. Symmetry gives the reverse implication, and universal blocks follow by negation. Notice that at each step only one tuple and its finite ancestors are added. There is no need to choose extensions simultaneously for infinitely many Boolean branches.

The root-only map in I_δ therefore proves G and B agree on φ. But G is well-founded and B is not. As φ was arbitrary, no sentence of this logic defines well-foundedness in any model of ZF+¬DC.

Conversely under DC, well-foundedness is equivalent to absence of a descending ω-sequence and is defined by the sentence
    ∀(x_n)_{n<ω} ∨_{n<ω} ¬E(x_{n+1},x_n),
an L_{ω₁ω₁} sentence. This completes the equivalence.

## Scope and provenance

A standard symmetric model of ZF in which DC fails (for instance the first Cohen symmetric model, obtainable relative to ZFC) now yields the requested relative consistency statement. The proof itself is carried out in ZF+¬DC, without a transfer from atoms or a restriction on the cofinality of ω₁. The tree and extension argument in fact works with any uncountable initial cardinal λ replacing ω₁, with well-orderable quantifier blocks of size <λ and arbitrary set-sized Boolean conjunctions: the ancestor enumeration has well-orderable cardinality <λ and the deletion process and unused-child argument use only that bound. The primary claimed result here is the ω₁ case asked by Q3.3.

The original DKO definition of infinitary syntax and precise second question were checked in the preprint's §2–3; the ordinary DC implication is already noted there. Classical infinitary-model-theory back-and-forth techniques are standard, but searches by the source identifier, author names, and exact terms on well-foundedness/infinitary definability, including the public WRS and TruReTuring indexes, did not locate this countable-tuple converse. The finite-path construction and deterministic deletion ordinal are spelled out to avoid hidden choice assumptions. This is a candidate proof pending specialist review, not a guarantee of priority.
