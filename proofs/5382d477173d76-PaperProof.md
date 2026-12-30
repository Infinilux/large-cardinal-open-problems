# A descriptive-set-theoretic proof of completeness of separators

**Status:** complete candidate answer to the *method-of-proof* question, not a claim that the separator completeness theorem itself is new. ZFC; no determinacy hypothesis, recursion theorem, or admissible-set machinery is used. No Lean verification or external review yet.

## 1. Question and provenance

Jun Le Goh's Problem 5 in the Tianyuan 2025 problem collection, [arXiv:2507.03972v1 §3](https://arxiv.org/html/2507.03972v1#S3), asks for a descriptive-set-theoretic proof of an established recursion-theoretic result: every coanalytic separator of the well-founded trees and trees with exactly one infinite branch is coanalytic-complete under continuous reductions. The theorem is credited to Goh. Jean Saint Raymond proved the requisite complete-pair theorem in *Complete pairs of coanalytic sets*, Fund. Math. 194 (2007), 267–281, [Theorem 23, p. 279](https://www.impan.pl/shop/publication/transaction/download/product/89210#page=13). We use that theorem, not Goh's completeness proof.

Here is a short proof entirely in terms of universal sets, continuous inverse images, and the classical coanalytic reduction property. It gives a single continuous parametrized reduction that works for all coanalytic sets simultaneously once a separator is fixed.

## 2. A general boldface pointclass lemma

Let X = Baire space. Let Y be Polish. Let Gamma be a boldface pointclass on the finite powers of X and on Y, closed under continuous preimages between these spaces (including the natural homeomorphisms), with the following two properties:

* There is a universal Gamma set U ⊆ X × X and a universal Gamma set V ⊆ X × X³. Thus every Gamma set of X (respectively X³) is a section U_a (respectively V_b).
* Gamma has the reduction property on X³: for M,N in Gamma, there are disjoint Gamma sets P ⊆ M and Q ⊆ N with P ∪ Q = M ∪ N.

Suppose C0,C1 ⊆ Y are disjoint and are jointly semi-complete for Gamma pairs: for any disjoint Gamma subsets P0,Q0 of X there is a continuous map into Y sending P0 into C0 and Q0 into C1. Exact inverse images, as in ordinary pair completeness, are more than sufficient.

**Theorem.** There exists one continuous F:X³→Y, depending on the pair and the universal sets but not on a separator, such that for every S∈Gamma(Y) with C0⊆S⊆Y\C1, there is b∈X satisfying, **simultaneously for every a,x∈X**,

    (a,x)∈U  iff  F(a,b,x)∈S.

In particular every such S is Gamma-complete for continuous reductions from X.

**Proof.** On X³, write

    M = {(a,b,x):(a,x)∈U},
    N = {(a,b,x):(b,a,b,x)∈V}.

Both are Gamma by continuous pullback. Apply reduction to obtain P⊆M and Q⊆N, disjoint Gamma sets with P∪Q=M∪N. Use a fixed homeomorphism X≅X³ (interleaving the coordinates of three reals) to apply semi-completeness, obtaining a continuous F:X³→Y with F[P]⊆C0 and F[Q]⊆C1.

Now fix any separator S of the required complexity. The set

    H = {(a,c,x):F(a,c,x)∈S}

belongs to Gamma by continuity. Universality of V gives a b with V_b=H. This is just one section of a universal set, chosen after F was constructed; it does not require any recursive fixed-point theorem or a definable selection of b.

For each a,x, set z=(a,b,x). By the definition of N and by V_b=H,

    z∈N iff (a,b,x)∈H iff F(z)∈S.

We prove z∈M iff F(z)∈S.

* If z∈M but F(z)∉S, then z∉N. The union equality and Q⊆N imply z∈P, so F(z)∈C0⊆S, contradiction.
* If z∉M but F(z)∈S, then z∈N. The union equality and P⊆M imply z∈Q, so F(z)∈C1, disjoint from S, contradiction.

This gives the stated equivalence. For a particular Gamma set A⊆X, choose a with U_a=A; x↦F(a,b,x) is a continuous reduction of A to S. QED.

The same argument works without the uniformity in a by using a fixed target set A and a universal Gamma set on X².

## 3. The coanalytic application

The boldface pointclass Pi^1_1 has universal sets on finite products, is closed under continuous inverse images, and has the classical reduction property (Kuratowski's coanalytic reduction theorem; see, for example, Kechris, *Classical Descriptive Set Theory*, §35). The universal sets can be constructed without effective recursion theory by coding ordinary trees on finite products of N with reals: the complement of a universal analytic set is universal coanalytic, and a homeomorphism of Baire space with its finite powers gives the required arities.

Let Y=Tr, the closed Polish space of trees on N encoded by their node-membership bits. WF consists of trees with no infinite branches; UB consists of trees with exactly one infinite branch. By Saint Raymond 2007, Theorem 23, (WF,UB) is a complete coanalytic pair in Y. Applying the theorem with Gamma=Pi^1_1 and C0=WF, C1=UB proves that every coanalytic S with WF⊆S and S∩UB=∅ is Pi^1_1-complete under continuous reductions. A separator given in the opposite orientation uses the reversed pair. The analytic case follows by taking complements and reversing the pair.

Consequently the exact 2025 method question has an affirmative candidate answer: the proof uses only classical descriptive set theory, and also supplies the uniform universal family F for all separators. It does not give effective reductions for prescribed lightface indices; those stronger claims remain Goh's established recursion-theoretic work. Nor does it prove that arbitrary Borel-inseparable pairs are complete in ZFC.

## 4. Audit and priority

* No circularity: F is obtained before the separator S, and b is chosen from the already defined coanalytic pullback H. Both possible truth-value disagreements are ruled out by the disjoint reduction, not by assuming a Wadge lemma.
* Goh's [2021 lecture, pp. 20–22](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/1/16136/files/2022/09/goh_inseparable_slides_BEST.pdf) explicitly states the original completeness result and notes the recursion-theoretic method. Our proof is a boldface diagonal argument using universality instead. The general conclusion relates to Goh's general pointclass results; we do not claim priority over these.
* Public arXiv/web and repository keyword searches found no indexed answer to the exact 2025 method question using the displayed universal-set argument. Direct full live WRS/Hexagon/aiXiv/AFTD catalogues were not verifiable; novelty of the alternative argument is provisional. This is a methodological answer, not a newly established separator-completeness theorem or a claimed 4.2+/5 breakthrough.
