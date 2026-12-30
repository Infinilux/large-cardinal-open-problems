# A choice-free topological Banach fixed-point theorem

**Status:** complete candidate paper proof in ZF, not formally verified in Lean. This addresses the open question in Paul Howard and Eleftherios Tachtsis, [*On the set-theoretic strength of a topological Banach fixed point theorem for continua*, Topology Proceedings 55 (2020), 295–313](https://topology.nipissingu.ca/tp/reprints/v55/tp55020p1.pdf), explicitly stated in their abstract on p. 295. The original theorem under AC is Steprāns–Watson–Just, [*A topological Banach fixed point theorem for compact Hausdorff spaces*, Canadian Mathematical Bulletin 37 (1994), 552–555](https://doi.org/10.4153/CMB-1994-081-0), Definitions 2–3, Lemma 1, Proposition 4 and Theorem 4. We remove the backward-orbit choice in Proposition 4 and the maximality argument in Theorem 4. We also characterize all onto J-contractions without assuming connectedness.

The source priority search used the exact paper title, author names, J-contraction and ZF terminology, and the accessible public Hexagon search/index and arXiv/web results. No later proof of the exact ZF assertion was located in this limited search; this is not an exhaustive novelty claim.

## 1. Definitions and elementary facts

Work throughout in ZF, with compactness meaning that every open cover has a finite subcover. A continuum is a nonempty compact connected Hausdorff space. A continuous self-map f of a compact Hausdorff space X is a J-contraction (in the original Steprāns–Watson–Just sense) if for every open cover there is a finite open refinement V which covers X and for which each V∈V has f[cl(V)]⊆W for some W∈V. Closures here are in X.

Every positive finite iterate of a J-contraction is again a J-contraction: a finite contractive cover for f is contractive for every iterate, by iterating the successor operation. This uses at most finite choice, which is a theorem of ZF.

If B is a closed forward invariant subset of X, f restricted to B is a J-contraction. For an open cover U of B, take the open cover of X consisting of X\B and *all* open O⊆X such that O∩B is in U. No simultaneous choice of open extensions is made. A finite J-contractive refinement restricts to the desired finite cover of B, dropping empty restrictions. Indeed cl_B(V∩B)⊆cl_X(V)∩B, and the image of this subset is contained in the restricted successor member by forward invariance.

## 2. The key choice-free backward-limit lemma

**Lemma.** Let f:X→X be a surjective J-contraction of a nonempty compact Hausdorff space. If U⊆X is open and f[U]⊆U, then f^{-1}[U]=U. In particular, if f[cl(U)]⊆U, then U is clopen.

**Proof.** The inclusion U⊆f^{-1}[U] follows from the assumption. Suppose there exists z∉U with y=f(z)∈U. For every n≥0 put
\[
       K_n=\{x\in X:f^n(x)=z\}.
\]
These sets are nonempty by surjectivity of finite iterates, and all are contained in X\U by forward invariance. They are sets defined by Separation, not points selected from different fibers. Define the closed tail sets
\[
       F_n=\overline{\bigcup_{k\ge n}K_k},\qquad
       A=\bigcap_{n<\omega}F_n .
\]
The F_n form a decreasing sequence of nonempty closed sets. Compactness in ZF gives A≠∅ by the finite intersection property. Since X\U is closed, A⊆X\U. For n≥1, f[K_k]⊆K_{k-1} for every k≥n; continuity therefore implies f[F_n]⊆F_{n-1}. It follows that f[A]⊆A. In particular y∉A.

The two open sets X\A and X\{y} cover X. Choose a finite J-contractive refinement V. Write
\[
       O=\bigcup\{V\in\mathcal V: V\cap A\ne\varnothing\}.
\]
Then A⊆O and y∉O, since a refining member cannot meet both A and {y}. Also f[O]⊆O: for a member V meeting A, take a∈V∩A; any successor W containing f[cl V] meets A at f(a). No family of choices is used in this implication.

Because A is a nonempty subset of the open set O and A⊆F_0, the set O intersects ⋃_{k≥0} K_k. Choose one point x in this intersection and one k with x∈K_k. Forward invariance of O now gives f^{k+1}(x)=y∈O, a contradiction. Thus f^{-1}[U]=U.

Finally, if f[cl U]⊆U, then cl U⊆f^{-1}[U]=U; hence U is closed. ∎

This is a replacement for the infinite chosen backward orbit used in the 1994 proof. It obtains a forward invariant closed limit directly from *all* finite preimages and compactness. Neither dependent choice nor a Baire-category assertion is involved.

## 3. Surjective J-contractions on connected spaces

Let f be onto and let V be any finite J-contractive open cover, with empty members discarded. Choose a map σ:V→V witnessing contractivity. Every iterated image σ^n[V] is a cover because f is onto. The decreasing sequence of finite images stabilizes at a subcover W, on which σ is a permutation. Let m≥1 be a common multiple of its cycle lengths. For each W∈W we have f^m[cl W]⊆W. By §2 applied to the onto J-contraction f^m, every W is clopen.

If X is connected and has two distinct points a,b, the cover {X\{a}, X\{b}} contains no X, and neither does a refinement of it. But the nonempty subcover W just obtained consists of clopen sets; connectedness forces every nonempty member to be X. Contradiction.

Thus an onto J-contraction of a continuum has singleton domain, in ZF.

## 4. The full fixed-point theorem and uniform attraction

Let f be a J-contraction of a continuum X, not assumed onto. Set B_n=f^n[X], n≥0, and B=⋂_n B_n. The B_n are nonempty compact connected and, because X is Hausdorff, closed. They are explicitly defined and decreasing; compactness gives B≠∅.

We recall why the connectedness of B also needs no choice. Disjoint nonempty closed subsets C,D of B (if a disconnection existed) are compact. In a compact Hausdorff space disjoint compact sets have disjoint open neighborhoods: for a fixed point of C one uses the family of all Hausdorff-separating neighborhoods of the points of D and obtains a finite subcover of D; finitely many witnesses give one open neighborhood of the point disjoint from an open neighborhood of D. Taking the family of all such neighborhoods of the points of C gives a finite subcover of C, and finitely many witnesses yield disjoint open neighborhoods of C and D. This familiar compactness proof only selects from finite families. Call the resulting disjoint neighborhoods U,V. Every B_n meets both, since both C and D lie in B_n. Since B⊆U∪V, compactness applied to the decreasing closed sets B_n\(U∪V) yields some n with B_n⊆U∪V, contradicting connectedness of B_n. Therefore B is connected.

Forward invariance of B is immediate. For each y∈B, the nonempty closed sets B_n∩f^{-1}({y}) are decreasing: they are nonempty because y∈B_{n+1}=f[B_n]. Compactness gives a point in their intersection, so y∈f[B]. Hence f[B]=B. By §1 the restriction is a J-contraction, so §3 implies B={p}. Consequently f(p)=p. Any fixed point lies in every B_n, establishing uniqueness.

Moreover for any open neighborhood O of p, compactness applied to the decreasing closed sets B_n\O implies B_N⊆O for some N. Thus **all** forward orbits enter O simultaneously by time N and remain there thereafter. This is stronger than pointwise convergence and proves the full fixed-point theorem without choice.

## 5. Extra: exact characterization of surjective J-contractions in ZF

A continuous surjection f on a nonempty compact Hausdorff space is a J-contraction if and only if it is a homeomorphism and has a basis of clopen sets U periodic under inverse image, i.e., (f^m)^{-1}[U]=U for some m≥1 depending on U.

For necessity use the same finite-cover argument as §3, without connectedness. Given x∈O open, refine {O,X\{x}} by a J-contractive cover and take the cyclic subcover. The member containing x is contained in O, is clopen, and is fixed under inverse image by a positive iterate, by §2. These members form the desired basis. If x≠y, choose a basis member U containing x but not y, with (f^m)^−1 U=U. Equality f(x)=f(y) would imply f^m(x)=f^m(y), impossible. Thus f is injective; a continuous bijective map from compact to Hausdorff is a homeomorphism (its images of closed sets are compact, hence closed, in ZF).

Conversely, given that basis and an arbitrary open cover, compactness yields a finite cover by periodic clopen basis elements refining it. Include all their finitely many iterates under inverse image (each is periodic); the finite Boolean algebra generated by these sets is invariant under inverse image. Since f is a homeomorphism, its nonempty atoms form a finite clopen partition permuted by f. Each atom is contained in a member of the original cover and its closure is itself. The partition is therefore J-contractive. This proves the characterization.

In particular the periodic clopen partitions form an explicit directed system under common refinements, so every onto J-contraction is represented by its compatible finite permutation factors; the underlying space is the inverse limit of the finite partitions. For surjectivity of the natural map from X onto that inverse limit, any compatible family of atoms has the finite intersection property, and compactness yields its nonempty intersection. Injectivity follows from the clopen basis. No product compactness principle or choice of a sequence of partitions is needed.

## 6. Choice audit and scope

All compactness arguments are instances of the finite intersection property for an explicitly given family of closed subsets of the *given* compact space. Only finitely many witnesses are selected at any step, and all infinite sequences (iterates, sets of preimages, closures of tails) are obtained canonically by Replacement. In particular we do not select an infinite backward branch of a surjection, apply Zorn's lemma, use a well-order of the domain, or invoke BPI, DC, dependent multiple choice, or Baire's theorem.

The original 1994 finite cyclic subcover and invariant star ideas are credited; the new argument is the canonical backward-limit construction and its consequences. This answers the precise 2020 general ZF question affirmatively. It does not assert that every continuous self-map of a continuum has a fixed point, nor does it settle the distinct noncompact generalization asked in the 1994 paper.
