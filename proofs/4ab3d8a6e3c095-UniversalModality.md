# The universal-modality definability theorem for compact polyhedra

**Source.** David Gabelaia and Francesco Tognetti, *A class definability theorem for Compact Polyhedra*, [arXiv:2612.34321v1, §5.3](https://arxiv.org/html/2612.34321v1#S5.SS3), asks for the counterpart of its Goldblatt–Thomason theorem (Theorem 3.0.1) after adjoining the universal modality. We give an exact closure condition for arbitrary classes of the original nonempty compact polyhedra with their admissible polyhedral valuations.

## 1. Global reductions

Write [K] for the face poset of a finite triangulation K, ordered by inclusion of nonempty faces, viewed as a Kripke frame. A p-morphism f between posets is a monotone map with the back property: if f(x)≤y, then some x'≥x has f(x')=y.

Say P globally face-reduces onto Q if some pair of their finite triangulations L,K admits a **total surjective p-morphism** [L]→[K]. Unlike the paper's face up-reductions, a proper open subspace of P is not permitted as domain.

This definition does not depend on the initial triangulations: if [L]→[K] is such a map, for any other triangulation K' of Q take a common finite subdivision K* of K and K'. Apply source Proposition 1.2.12 to the original map with its domain the entire [L]. The lifted map has domain the entire face poset of the subdivision of L and remains surjective. Compose it with the surjective subdivision map [K*]→[K'] of source Lemma 1.2.10. Hence every target triangulation is accessible from a triangulation of the same P.

## 2. Characterization

**Theorem.** A class C of nonempty compact polyhedra is definable by a set of formulas of the Boolean modal language with the interior box and universal modality [∀] if and only if it is closed under global face-reductions. Closure under finite disjoint unions is not required.

**Proof of preservation.** By the source's realization of the finite face poset as a closure algebra (Proposition 1.2.8) and Lemma 1.2.9, the carrier map transfers all formulas with ordinary box for valuations realized on a triangulation. It also transfers the universal modality because the carrier map is surjective: a formula holds at every point iff its face-poset counterpart holds at every face. Every finite list of admissible valuations is realized on a common finite triangulation by the source's common-subdivision construction. Thus, if a formula fails on Q, its failure is witnessed on some finite [K]. For a global face-reduction from P, the triangulation independence just proved gives a total surjective p-morphism [L]→[K]. Pull back the valuation along this map. The ordinary box commutes with pullback by monotonicity and the back condition, and the universal box commutes by surjectivity. Realize this valuation on P to obtain failure there as well. Hence all formulas valid on P are valid on Q, proving necessity of closure.

**Proof of sufficiency.** For any nonempty finite poset F, introduce a propositional variable p_f for each f∈F. Let D_F be the conjunction of the following formulas:
 
- [∀] (exactly one of the p_f holds);
- for each f∈F, [∀](p_f → (□(∨_{g≥f} p_g) ∧ ∧_{g≥f} ◇p_g));
- for each f∈F, ⟨∀⟩ p_f, where ⟨∀⟩ is the dual existential modality.

On any nonempty posetal frame X, D_F is satisfiable precisely when there is a total surjective p-morphism X→F. Indeed the first part defines the label map, the second expresses exactly monotonicity and back, and the last expresses surjectivity. Conversely label each point according to any such p-morphism. D_F has global truth value (it holds everywhere or nowhere under any fixed valuation).

Suppose C is closed under global reductions and Q∉C. Fix any finite triangulation K of Q. There cannot be a surjective p-morphism from any face poset of a triangulation of any member of C onto [K], by closure. Hence ¬D_[K] is valid on every P∈C: any countervaluation would be realized on a finite triangulation of P and yield exactly such a prohibited map. But ¬D_[K] fails on Q under the admissible valuation labeling each relative face interior by its own face; the identity of [K] is a surjective p-morphism. Thus each excluded Q is separated by a finite formula valid on all of C. In particular the set of all universal-modal formulas valid on C defines exactly C, including the empty class (defined by falsity since the underlying spaces are nonempty). ∎

The reduction condition is equivalently the family-level criterion that if every triangulation of Q is the total p-morphic image of a triangulation of some member of C (which could a priori depend on the triangulation), then Q∈C. Triangulation independence shows that even one witness suffices.

The source's example for connectedness shows why disjoint-union closure cannot remain a requirement. Replacing total global mappings by partial proper open-domain mappings would lose the preservation of the universal modality; the proof uses totality and surjectivity explicitly.

## 3. Relation to existing work and source audit

The finite-frame global diagram formula is classical, not new: see Goranko, [*Modal logic of almost sure frame validities in the finite*, §§2.3–2.5](https://titan.dcs.bbk.ac.uk/volumes/volume13/Goranko.pdf), and Goranko–Passy (1992). The topological theorem of ten Cate–Gabelaia–Sustretov, [arXiv:math/0610357, Theorem 5.3](https://arxiv.org/pdf/math/0610357#page=28), treats arbitrary subsets as valuations and has different closure/reflection conditions. Our statement concerns the specific admissible-valuation compact-polyhedron setting; it uses Gabelaia–Tognetti's Proposition 1.2.12 for subdivision lifting in a way that yields the pairwise total reduction criterion. The source explicitly asks this transfer question in its 21 Dec 2026 version. Search by paper ID, title, authors, and global modality/face reduction, including WRS actual problem index, found no directly matching answer. The neighboring reachability-modality question is not solved here. Candidate proof pending external review.
