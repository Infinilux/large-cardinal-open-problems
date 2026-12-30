# Stability is the least n-variable dividing line

**Source.** Joonhee Kim, *n-variable theorems for dividing lines characterized by positive consistency-inconsistency configurations, and their applications to preservation problems*, [arXiv:2609.36394v4, Question 8.12](https://arxiv.org/html/2609.36394v4#S8), asks whether every dividing line in the paper's class contains all stable theories. Question 8.11 asks the special case for algebraically closed fields. We answer both affirmatively, counting the more general question once. (In v1 these questions have different numbering.)

**Theorem.** For every D in the class of Definition 3.4, D_stable⊆D. In fact only the cofinality and singleton-type condition on the positive and negative index sets are needed for this inclusion.

**Proof.** Write D=D^{L*,I*}_{X,Ybar} for the original quadruple. Suppose a stable complete theory T fails D. By Definition 3.4 there exist a formula φ(x,y) and generalized indiscernibles (a_η : η∈I*) in a sufficiently saturated model such that the set {φ(x,a_η):η∈X} is consistent but the corresponding set on each Y∈Ybar is inconsistent. Choose b realizing the consistent set.

Let A be the set of all coordinates of the parameter tuples a_η. Since T is stable, the local φ-type of b over this arbitrary parameter set is definable: there is a formula d(y,c) with a finite tuple c of parameters from A such that for all η∈I*,

    φ(b,a_η) iff d(a_η,c).

Here we use the standard definability-of-types theorem for stable formulas over arbitrary sets, e.g. Marcus Tressl, [*Stable Formulas and Theories*, Theorem 1.8(8)](https://personalpages.manchester.ac.uk/staff/marcus.tressl/papers/stable.pdf#page=7). Choose a finite set Z⊂I* such that all parameters of c occur among the a_ζ for ζ∈Z. Fix an enumeration of Z and regard d as a formula with parameters from that tuple (selecting the needed coordinates).

By the original cofinality condition (Definition 3.1(iv), required in Definition 3.3(iii)), choose an L*-embedding f:I*→I* whose image is disjoint from Z, satisfying:

- index tuples of the same L*-type within f(I*) still have the same type after adjoining the fixed enumeration of Z;
- f(I*)∩X has the same finite index types as X.

Select any Y∈Ybar. For each ν∈f(Y), its singleton index type is realized in X, by Definition 3.3(v) and preservation by f. Hence some η∈f(I*)∩X has the same singleton type as ν. The first cofinality property gives equality of the joint index types νZ and ηZ. Indiscernibility then gives equality of the joint model-theoretic types of (a_ν,a_Z) and (a_η,a_Z). As η∈X, d(a_η,c) holds, so d(a_ν,c) holds as well. Therefore φ(b,a_ν) holds for every ν∈f(Y).

But f is an index embedding, so the parameter families on Y and f(Y) have exactly the same finite types by generalized indiscernibility. The required inconsistency on Y transfers to f(Y) by compactness, contradicting the common realization b. Thus no stable T can fail D. ∎

The paper already places D_stable itself in its class, so D_stable is its least element under inclusion, exactly as conjectured in the discussion after Question 8.12. Since every algebraically closed field theory is stable, Question 8.11 has a positive answer directly, not a separate independent result for counting purposes.

## Source and priority audit

The latest v4 dated 16 Oct 2026 states Question 8.12 explicitly, and Definitions 3.1(iv), 3.3(iii),(v), 3.4 have been checked in that version. The stable-type definability theorem is classical and credited; the argument applies it to the exact cofinality condition of this paper. Checks of the actual WRS index for the source and dividing lines, exact paper/title/author searches and Hexagon, AIxIV, TruReTuring, Transoperability found no directly matching answer; the author's public October presentation described the original framework. This is a candidate proof pending external review.

## Higher-arity extension and Question 10.27

The same proof works verbatim for the higher-arity class of Definitions 10.1(iv), 10.2 and 10.4: regard each k-tuple of indices as a concatenated parameter tuple, use stable definability of the resulting local formula, and collect the finitely many individual index coordinates needed for its defining parameters into Z. The higher-arity cofinality condition ensures f(I*)^k∩X has the same finite types as X, while condition (v) ensures every negative k-tuple's type occurs there. Equality of joint types over Z follows from the same condition applied to the finite index tuples. The identical contradiction proves that the higher-arity class has the very same least element, because the source Remark 10.5 includes the original class.

**Question 10.27, negative answer as literally defined.** The source asks whether avoidance of an arbitrary single-consistency straight pattern lies in the higher-arity class, or whether a condition on the index structure suffices. Definition 10.26 says “single-consistency” means that the consistency family C has exactly one member and the inconsistency family is empty; no further restriction is imposed.

Take arity 1 and index structure (Q,<). Let C contain the single pair ({0}, Q∖{0}), and let the inconsistency family be empty. This is even a complete straight pattern with both its positive and negative sets nonempty. In the complete stable theory of an infinite set with equality, take any family of pairwise distinct elements indexed by Q; it is generalized indiscernible (finite tuples of the same order type have the same equality pattern). The formula x=y and realization x=a_0 witness exactly the required positive and negative instances. Thus the stable pure equality theory exhibits the pattern and is excluded from its avoidance class. Our higher-arity extension proves that every member of the proposed class contains that stable theory. Hence this avoidance class cannot belong to the higher-arity class, giving a counterexample for a familiar, nondegenerate index structure.

Moreover, no condition solely on a nonempty index structure can suffice for *every* single-consistency straight pattern allowed by the literal Definition 10.26: take the consistency family {((I*)^n,∅)} and empty inconsistency family, for positive arity n. A constant indiscernible family and an identically true formula witness this pattern in the stable pure equality theory (indeed in any complete theory), so its avoidance class again fails the necessary inclusion of stability. This observation relies on the literal definition allowing this degenerate pattern; conditions restricting the pattern itself may have a different answer. The first counterexample above needs no empty positive or negative part.

This is a separate explicit question from Q8.12, with a negative answer under the stated definitions. Source v4 Definition 10.26 and Q10.27 were checked directly; exact phrase and paper-ID searches found no direct prior reply.
