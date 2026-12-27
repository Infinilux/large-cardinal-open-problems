# The exact uniform ultrafilter criterion for embedding an ultrapower into its direct power

**Candidate paper answer to Pedro Teixeira Yago, [Embeddings, ultrapowers and direct powers, Open Problem 2](https://arxiv.org/html/2608.07780v3#S3), latest v3 (14 August 2026).** The question asks for a sufficient condition depending only on the ultrafilter, and conjectures that no such criterion exists. The principal case is already noted in the paper. We show that it is the only uniform sufficient case, even when structures are restricted to one binary relation language; moreover, the optimal bounded-cardinality condition is precisely the appropriate completeness. This settles the nontrivial uniform reading, not a classification of embeddings for individual arbitrary structures.

## Theorem

Let U be an ultrafilter on a nonempty set I and κ an infinite cardinal. The following are equivalent (in ZFC):

1. For every structure A of cardinality at most κ in any finitary signature, A^I/U embeds into the direct power A^I.
2. This holds for every ordinal λ≤κ with its single strict-order relation.
3. U is κ^+-complete.

In particular, an ultrafilter admits the embedding for every structure of arbitrary size if and only if it is principal. For every nonprincipal ultrafilter, even an arbitrarily highly complete one, there are structures for which the embedding exists and structures for which it does not.

### Proof

(3) implies (1). Every f:I→A has a fiber in U, by the partition form of κ^+-completeness (the original paper's Proposition 3.2, attributed to Chang–Keisler). Thus every element of the ultrapower is the equivalence class of a constant function. The canonical diagonal map from A onto its ultrapower is an isomorphism by Łoś. Composing the inverse with the diagonal embedding into the direct power proves the claim. (1) implies (2) immediately.

For (2) implies (3), suppose U is not κ^+-complete. Let λ≤κ be the least cardinal admitting a partition I=⋃_{α<λ}X_α into sets none of which belongs to U. The partition criterion ensures existence, and λ is infinite because U is an ultrafilter. For every β<λ the union Y_β=⋃_{α≤β}X_α is not in U: otherwise the partition into the X_α for α≤β together with I\Y_β (omitting any empty parts) would give a partition of I of cardinality less than λ with no U-member, contradicting minimality.

Define f:I→λ by f(i)=α for i∈X_α. In the ultrapower of the strict linear order (λ,<), Łoś's theorem gives [constant β]<[f] for every β<λ. The diagonal elements form a strictly increasing copy of λ, so these elements together with [f] form a strictly increasing copy of λ+1.

Any embedding into the direct power of (λ,<) would send these elements to a pointwise strictly increasing sequence indexed by λ+1. Project to any one coordinate of I. This gives a strictly increasing map λ+1→λ, which is impossible by induction: its value at α must be at least α, including at α=λ. Thus no embedding exists, not merely no embedding that chooses representatives of the ultrapower classes. This proves the equivalence.

For the unbounded assertion, principal U is immediate. If U is nonprincipal, the singleton partition is a partition into nonmembers, so it is not |I|^+-complete. Apply the theorem. Finally, for the same U and a pure equality structure with universe λ, choosing a representative from each equivalence class gives an injection into λ^I, hence a structure embedding. If a common signature {<} is desired, interpret < as empty in that structure, and compare with the actual strict ordinal order on the same λ. The ultrapower of the empty relation still has empty relation. Hence even for a fixed cardinality and fixed binary signature, the ultrafilter by itself cannot determine the answer for each structure. ∎

## Related first question (supplement; not a full answer to Open Problem 1)

When definability permits parameters, there is a simple negative answer to the first yes/no clause of Open Problem 1. Let A=B be the pure equality structure on ω and U be a nonprincipal ultrafilter on ω. In its ultrapower, let a=[n↦n], b=[n↦n+1]. The transposition of a and b fixing everything else is an automorphism definable with parameters a,b. Suppose it were induced by the paper's maps u and h, so that [f] is sent to [u∘f∘h]. Since the transposition fixes all diagonal elements, u must be the identity. Such an induced map then commutes with the externally defined operation D on the ultrapower given by [f]↦[2f]. But the transposition fixes D(a)=[n↦2n], whereas D of the image of a equals D(b)=[n↦2n+2], a distinct class. Contradiction. The four classes in this argument are pairwise distinct because their pairwise equalities occur on finite sets only. The transposition is definable in pure equality with the specified two parameters. This argument does not address parameter-free definability, nor the general necessary-and-sufficient classification sought in the second clause of the original question; we do not count Problem 1 as fully solved.

## Context and audit

The original v3 §3 gives the standard partition/completeness equivalence and discusses a structural sufficient condition involving a cardinal invariant of the ultrapower, as well as the principal case and order obstructions. Its order discussion does not formulate the minimal bad partition argument, uniform all-structures dichotomy or the sharp bounded-cardinality equivalence for arbitrary embeddings. Version 2 contained a different infinitary-signature statement about a choice of representatives, removed in v3. Our proof uses only one binary relation and rules out all embeddings for the bad ordinal, including non-representative ones. The equivalence itself is elementary and rests on classical ultrafilter completeness and ordinal arithmetic; these are credited rather than claimed as new. Current WRS paper/answer and TR detailed indexes and public source/title/term searches yielded no direct prior resolution of this exact question; not a priority guarantee. Candidate paper proof, no external review or Lean verification yet.
