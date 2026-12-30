# In ZF, CUC is equivalent to PS_0 and PS_1

Source: Tachtsis–Wajch, [Constructing crowded Hausdorff P-spaces in set theory without the axiom of choice](https://arxiv.org/html/2510.11935v1#S11). The central Question 11.1 and the reverse implications in 11.12 receive affirmative answers. Also answers the localized Questions 11.3(1) and 11.4. One central theorem, with direct consequences not double counted. Candidate paper proof, not Lean-verified or peer-reviewed.

The key local theorem is stronger than the global implication.

**Theorem (ZF, also ZFA).** For an infinite set X, the space S(X,[X]^{<=omega}) of finite subsets of X with the source topology is a P-space if and only if the countable subsets of X form a sigma-ideal.

A P-space is one in which every countable intersection of open sets is open. CUC is the statement that a countable union of countable sets is countable. PS_0 is the assertion of this P-space property for every uncountable X, and PS_1 its weaker statement that every uncountable X has an uncountable Y⊂X with this property.

## 1. Canonical transversal lemma in ZF

Assume [X]^{<=omega} is a sigma-ideal. Let A be any family of nonempty finite subsets of X (a hypergraph), not necessarily well-orderable. A transversal is a subset meeting every member of A. If A has a countable transversal, there is a **canonically defined** countable transversal depending only on A (and not on any enumeration or initially chosen transversal).

First, any countable transversal D contains an inclusion-minimal transversal. Choose a single enumeration of D (possible since D is countable; if finite enumerate its elements finitely). Scan the enumeration, deleting the current element whenever the remaining set is still a transversal. At the limit retain the set of points never deleted. Every edge is finite: if it lost all of its hits, all those finitely many deletions would have occurred at a finite stage, contrary to maintaining the transversal property. If an element d survives, the attempted deletion failed and there was an edge meeting the then-current set only at d, which still meets the final set only at d. Thus the final set is inclusion-minimal. This is a single recursion, not countable choice.

Define U(A) to be the union of all inclusion-minimal countable transversals of A. Use the same definition even for an edge family containing the empty set (then U(A)=empty since no transversal exists), or with no countable transversal. For empty edge family U(A)=empty as well. The definition is intrinsic by Separation and Union, with no choice.

We prove U(A) is countable. First assume all edges have size at most k (induction on k, with the zero-edge cases just described). If there is no countable transversal, there are no terms in the union. Otherwise fix ONE countable transversal C. For each x∈C set A_x={e\{x}: e∈A, x∈e}, whose edges have size at most k-1, possibly empty. Each U(A_x) is countable by induction (including the no-transversal case). Hence
  C ∪ union_{x∈C} U(A_x)
is countable, by the sigma-ideal assumption: the indexed family is definable, and C is countable. There is no simultaneous selection of witnesses.

Every inclusion-minimal countable transversal D lies in this union. Indeed if d∈D\C, there is a private edge e of d, i.e. e∩D={d}, since D\{d} is not a transversal. Choose x∈C∩e, which is nonempty. Necessarily x∉D. Then D is a transversal of A_x: any e'∈A containing x met D in some other element. Choose an inclusion-minimal transversal D'⊂D of A_x by the deletion construction. Because e\{x} belongs to A_x and its intersection with D is {d}, D' contains d, proving d∈U(A_x). This argument is pointwise and uses only existential choices for one d at a time. The induction is complete.

For arbitrary finite edge sizes, define A_{<=k}={e∈A:|e|<=k}. For any inclusion-minimal countable transversal D of A and d∈D, a private edge e has finite size k. The deletion construction inside D gives a minimal countable transversal of A_{<=k}, which must contain d because e belongs to it. Hence
  U(A) ⊂ union_{k∈omega} U(A_{<=k}),
a countable set by the sigma-ideal assumption. Finally U(A) contains at least one minimal transversal whenever there exists a countable transversal of A, so it is itself a countable transversal. Empty edge family is harmless, with empty transversal. This proves the lemma.

## 2. The local P-space criterion

In S(X,[X]^{<=omega}), the basic neighborhoods of the empty set have the form B_(empty,z)={y∈[X]^{<omega}:y∩z=empty} where z is countable. Given any sequence (O_n) of neighborhoods of empty, for each n separately some countable z satisfies B_(empty,z)⊂O_n. Put A_n=[X]^{<omega}\O_n, which contains only nonempty finite sets, and has z as a transversal. By §1 the countable set U(A_n) is canonically available; thus the entire sequence (U(A_n)) is definable in ZF, without choosing the z's as a sequence. Let Z=union_n U(A_n), countable by the sigma-ideal assumption. Every finite y disjoint from Z avoids every A_n, so
  B_(empty,Z)⊂ intersection_n O_n.
The empty point is a P-point; translation by symmetric difference gives the property at every point (source Theorem 3.6(ii)).

Conversely, given countable z_n, apply the P-point property to the basic neighborhoods B_(empty,z_n). A countable Z whose basic neighborhood lies in their intersection must contain every z_n, by testing singletons outside Z. Thus their union is countable. This is also the special case of the source Theorem 3.6(i). The theorem is proved without additional choice principles.

## 3. Exact responses to the paper

- Q11.1: CUC implies the sigma-ideal property for all X (source Theorem 7.4(a)). Thus CUC implies PS_0, hence also PS_0(II) and PS_0(C) by Theorem 7.9.
- Q11.12: all three principles in source Theorem 7.4(b) are equivalent, CUC iff PS_1 iff PS_0. The original forward implications PS_0⇒PS_1⇒CUC are credited to the authors. The new reverse implication is the theorem above.
- Q11.3(1): suppose cf(omega_1)=omega_1 and X is well-orderable. For a sequence of countable subsets of X, equip X with a fixed well-order. The order types alpha_n of these subsets are countable ordinals, with canonical enumerations by the respective order types. By regularity sup_n alpha_n<omega_1. Hence their union is the image of a subset of the countable set omega×sup_n alpha_n, so [X]^{<=omega} is a sigma-ideal. The theorem gives the requested P-space conclusion. The reverse for all well-orderable X follows from source Theorem 5.4 applied to X=omega_1. Therefore the exact condition is regularity of omega_1. Q11.3(2) reduces to the separate issue CMC(aleph_0,infinity)⇒regularity of omega_1, which is left open.
- Q11.4: CUC_DLO says that a sequence of countable sets each supplied with a linear order has countable union. Fix any linearly orderable X and a linear order on X. Give all countable subsets in a sequence the inherited order; CUC_DLO shows their union countable. By the theorem, S(X,[X]^{<=omega}) is a P-space. Conversely, if every uncountable linearly orderable X has this property, take an arbitrary sequence of countable linearly ordered sets. Their disjoint tagged sum has a lexicographic linear order. If uncountable, the theorem forces the union of its countable tagged blocks to be countable, contradiction; thus the original union is countable. So the two statements are equivalent.
- Q11.10: WOAM implies CUC by Keremedis–Tachtsis–Wajch, [Monatshefte für Mathematik 196 (2021), 67–102](https://doi.org/10.1007/s00605-021-01582-0), Proposition 8(i). Combining that existing implication with the new CUC theorem gives WOAM⇒PS_0, so Q11.10 is affirmative, not an additional count. Q11.9 reduces to the separate BPI⇒CUC question and is not claimed answered in ZF.
- N17: the authors' Theorem 7.12(2) records CUC and failure of PS_0(D) there. The theorem above yields PS_0, PS_0(II), PS_0(C), answering Q11.2(3) and (2). See the independent permutation-group proof in [ThreePermutationModelAnswers.md](ThreePermutationModelAnswers.md), which also directly handles N1 and the independent N53 question. The model-status consequences are not counted again.

## 4. Audit and scope

The central CUC question and the reverse implications are stated explicitly in the current arXiv version 2510.11935v1. The source notes that this is a central motivating question in §7, and its established reverse implication and Theorem 7.9 equivalences are credited above. WRS full answer/paper datasets and public TR open-problems index were searched by source ID, authors, title, and PS-space terms; no matching direct result found. The local criterion is for finite-subset points, not for the full power-set space or 2^X; it does not resolve the stronger choice questions about the latter. The theorem consists of one substantive solution, irrespective of how many paper question numbers it directly settles.
