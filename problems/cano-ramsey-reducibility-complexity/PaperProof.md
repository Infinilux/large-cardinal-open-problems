# Non-analyticity of the reducibility class for triple colorings

**Status (31 December 2026):** candidate complete paper proof in ZFC of the non-Borel answer to the unnumbered question following Proposition 5.23 in Cano–Di Prisco–Uzcátegui, *Combinatorics of Ramsey ideals*, [arXiv:2606.25477v1, p. 39, §5.3, Proposition 5.24](https://arxiv.org/pdf/2606.25477v1#page=39). In fact the class is coanalytic-hard under continuous reductions, incompatible with the proposition's claimed analyticity. We also give the exact analytic-completeness of its bad-witness relation and a dimension-uniform non-analyticity dichotomy. We do **not** claim the exact upper projective complexity of the reducibility class.

## 1. Definitions and the one prior input

For a countably infinite domain E and finite coloring c on [E]^m let hom(c) be the family of **infinite** subsets on which c is constant. A family F of triples is identified with its binary indicator coloring. This is the convention relevant here: the relation in source Proposition 5.24 quantifies over H in [ω]^ω; for a family of triples, being homogeneous is equivalent to either all triples in F or none in F.

For 2≤m≤n and finite r,k≥2 define

\[
\mathcal A_{m,r;n,k}=\{c\in k^{[\omega]^n}:\exists p\in r^{[\omega]^m}\ (\operatorname{hom}(p)\subseteq\operatorname{hom}(c))\}.
\]

The particular class asked about in the source is \(\mathcal A=\mathcal A_{2,2;3,2}\).

We need the established fact that **one fixed binary triple coloring c₀** admits no such binary pair refinement. There are two independent ways to cite this same input from the existing literature.

* Source Proposition 5.13 cites López-Abad–Olmos-Prieto–Uzcátegui-Aylwin, *Fσ-ideals, colorings, and representation in Banach spaces*, [arXiv:2501.15643, Theorem 6.6](https://arxiv.org/pdf/2501.15643#page=34). It gives a fixed triple coloring whose homogeneous-set ideal I has \(\omega\to(I^+)^2_s\) for all finite s≥2. In particular any binary pair coloring has an infinite I-positive homogeneous set; that set cannot be homogeneous for the fixed triple coloring, because all its homogeneous sets are in I.
* More directly, Theorem 6.6 itself explicitly states that the family of homogeneous sets for its fixed coloring conv of triples contains no family hom(p) for a binary pair coloring p. Its conv coloring uses an enumeration of the rational interval and tests whether two later rational values are within a distance prescribed by the first index.

Thus \(c_0\notin\mathcal A\). Nothing about this known non-refinability is claimed as new. The higher-dimensional generalization below requires only a single non-refinable coloring in the particular dimensions and color counts, not any stronger hierarchy theorem.

## 2. A continuous well-founded-tree reduction

Let Tr be the compact space of downward closed trees on \(\omega^{<\omega}\), viewed as a closed subspace of \(2^{\omega^{<\omega}}\). Write WF for its well-founded trees, i.e. trees with no infinite branch. It is classical that WF is Π¹₁-complete under continuous reductions, hence not analytic or Borel.

We state the reduction in its general form. Fix 2≤m≤n, r,k≥2, and assume
\[
 c_0\in k^{[\omega]^n}\setminus\mathcal A_{m,r;n,k}.
\]
Use the fixed countably infinite domain D=ω^{<ω}; transport colorings to ω by any fixed bijection. For each tree T define a coloring c_T of [D]^n. If its argument a consists entirely of nodes of T and is a chain under the initial-segment order, define

\[
 c_T(a)=c_0(\{|s|:s\in a\}).
\]

Otherwise define \(c_T(a)=0\). The lengths on a chain of distinct nodes are distinct, so the displayed set has exactly n elements. For a fixed a the chain test is independent of T and the membership test uses at most n coordinates of T. Consequently T↦c_T is continuous in the product topologies.

**Ill-founded case.** If b∈ω^ω is a branch of T, its full set of prefixes \(B=\{b\upharpoonright j:j\in\omega\}\) carries a copy of c₀ by the length bijection B→ω. Given any r-coloring p of [D]^m, restrict it to B and transfer by this bijection. Non-refinability of c₀ produces an infinite p-homogeneous H⊆B on which c_T is not homogeneous. Hence c_T∉A_{m,r;n,k}.

**Well-founded case.** Define the binary coloring p_T (using only two of the allowed r colors) of [D]^m by

\[
 p_T(a)=1\quad\Longleftrightarrow\quad a\subseteq T\text{ and }a\text{ is a chain}.
\]

There is no infinite 1-homogeneous set H: every node of H would be in T and every pair comparable, because m≥2 and each pair can be extended to an m-set from H. An infinite set of pairwise comparable distinct finite nodes has unbounded lengths and its union is a branch of the downward-closed T. Thus each infinite homogeneous H has color 0. No n-subset of H can be a chain contained in T, since n≥m and otherwise each of its m-subsets would have color 1. Therefore c_T has constant value 0 on [H]^n.

This proves the exact equivalence

\[
 T\in\operatorname{WF}\iff c_T\in\mathcal A_{m,r;n,k}.
\]

In particular for m=r=k=2 and n=3 with the previous section's c₀, we obtain WF≤_c A. The original Borelness question has a negative answer in ZFC. Indeed A is not even analytic, since continuous preimages preserve analyticity and WF is not analytic.

More generally, for any of the displayed finite dimensions and color counts, there is a dichotomy: either every n-coloring is refinable (the class A_{m,r;n,k} is the entire Polish space), or its reducibility class is Π¹₁-hard and not analytic. This requires no separate complexity theory for the particular coloring beyond the existence of one non-refinable instance. We do not assert non-refinability in every combination of parameters.

## 3. Exact complexity of the bad-witness relation

The source also introduces the relation

\[
 R_{m,r;n,k}=\{(p,c):\exists H\in[D]^\omega\ (H\in\operatorname{hom}(p)\setminus\operatorname{hom}(c))\}.
\]

For every 2≤m≤n and r,k≥2 this relation is Σ¹₁-complete.

First, the ternary predicate under the existential quantifier is Borel. On the Polish space [D]^ω×r^{[D]^m}×k^{[D]^n}, being p-homogeneous is closed (a failure is witnessed by two finite m-subsets), whereas not being c-homogeneous is open (witnessed by two finite n-subsets). Thus projection along [D]^ω is analytic.

For hardness use the same two continuous tree-dependent colorings p_T and c_T, this time choosing the fixed c* on [ω]^n to be **any nonconstant** binary coloring, for example the parity of the minimum of its argument. If T is well-founded, the argument of §2 proves that p_T has only 0-homogeneous infinite sets and these are all c_T-homogeneous. Therefore (p_T,c_T)∉R. If T has a branch b, its full set B of prefixes is p_T-homogeneous of color 1 and c_T|B is a copy of c*, which is nonconstant. Therefore (p_T,c_T)∈R. The coordinate map T↦(p_T,c_T) is continuous and reduces the analytic-complete set of ill-founded trees to R, proving the claim. In particular this holds for the actual pair/triple binary relation in Proposition 5.24.

## 4. Consequence for the asserted descriptive complexity

The source's proof of Proposition 5.24 treats its projection involving the infinite homogeneous set as a projection of an Fσ set along a compact domain. However [ω]^ω, the actual infinite-witness space, is not compact. In the larger compact space 2^ω, infinitude is a Gδ requirement, so the same argument does not give an Fσ projection after requiring infinitude. The reduction above shows the asserted Fσ conclusion for R cannot hold (indeed R is not Borel), and the asserted analytic conclusion for A also cannot hold. This is a correction at the level of the exact original definitions, not a changed notion of homogeneous set.

An immediate correct upper bound is

\[
 \mathcal A_{m,r;n,k}=\{c:\exists p\ \forall H\in[D]^\omega\ 
 (H\in\operatorname{hom}(p)\Rightarrow H\in\operatorname{hom}(c))\}\in\Sigma^1_2.
\]

Thus for the original parameters the present result localizes the complexity between Π¹₁-hardness and the general Σ¹₂ upper bound. Whether the class is coanalytic-complete or of higher complexity is not decided by this argument. In particular **Π¹₁-hard does not mean Π¹₁-complete** here.

## 5. Attribution and priority

The source is the June 2026 preprint, v1 as listed on [its arXiv abstract page](https://arxiv.org/abs/2606.25477), with the question and incorrect complexity conclusion at p.39. The existence of the initial fixed non-refinable triple coloring is due to López-Abad–Olmos-Prieto–Uzcátegui-Aylwin, Theorem 6.6, and is used entirely as a published/preprint input; the classical completeness of well-founded trees is standard descriptive set theory (e.g. Kechris, *Classical Descriptive Set Theory*, the chapter on coanalytic sets and ranks). The contribution is the explicit tree-chain reduction and its consequences, not either prior theorem.

The primary source and its arXiv revision history, repository search, and indexed public searches for this specific proposition and author names (including indexed AI-math archives) were checked as of 31 December 2026. No exact subsequent correction was located in that bounded search. Direct exhaustive WRS/Hexagon checking was unavailable, so this is a priority caveat, not an assertion of first discovery.

This is a paper-proof candidate. No formalization or external publication has been attempted.
