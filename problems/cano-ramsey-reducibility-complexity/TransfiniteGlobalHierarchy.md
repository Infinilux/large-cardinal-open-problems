# The global barrier Ramsey hierarchy does not stabilize at any countable rank

**Status (31 December 2026):** candidate ZFC paper proof strengthening [Cano–Di Prisco–Uzcátegui, arXiv:2606.25477v1, Q5.21](https://arxiv.org/pdf/2606.25477v1#page=37). The sharp, ordinary Schreier-barrier witness for Q5.21 is proved separately in [SchreierSeparation.md](SchreierSeparation.md). Here we establish a transfinite extension with some larger-rank uniform witness barrier. This concerns **global (non-hereditary) partition properties only**, not the hereditary rank-comparison questions 4.36–4.39.

## 1. Statement

For every countable ordinal ξ≥1 there is a proper Fσ tall ideal I on ω with the following properties:

1. For **every** barrier B on ω of rank ≤ξ and every finite coloring of B, there is an infinite I-positive homogeneous subset of ω.
2. There is a uniform barrier C on ω of rank >ξ and a binary coloring of C all of whose infinite homogeneous sets belong to I.

In particular, no bounded initial interval of the countable barrier ranks suffices for the non-hereditary Nash–Williams property, even among Fσ tall ideals. The proof is simultaneous over all barriers of the prescribed ranks, not just a chosen countable list.

Here a front is a family of finite increasing sets incomparable under proper initial segment such that every infinite increasing set has one of its members as an initial segment. A barrier additionally has incomparability under **inclusion**. Rank is the usual rank of the tree of initial segments, as in the source preceding Definition 4.23. We use the existence of uniform barriers of every nonzero countable rank and their rank invariance upon infinite restriction, recalled there, and the classical Nash–Williams theorem (source Proposition 4.24).

## 2. Uniform Borel bounds for bounded barrier ranks

We first establish an ordinal version of the selection lemma. Recall that a map between zero-dimensional Polish spaces has coordinate bound a (a nonzero countable ordinal) when the inverse of every clopen set is Δ⁰_a. For a product of countably many discrete coordinates it suffices to check coordinate equalities. A map of bound a pulls back every Σ⁰_b set to a Σ⁰_{a+b} set, and dually: for opens the pullbacks are unions of Δ⁰_a clopen-preimage tests, and the transfinite induction follows by countable unions of complements at lower levels, using strict increase of ordinal addition in its right argument. Thus the composition of maps with bounds a,b has bound at most a+b. This somewhat generous bound suffices also at limit ordinals. Continuous pre- and post-composition do not increase a coordinate bound.

**Lemma.** For every countable ordinal α there is a countable bound d(α) such that for each fixed barrier B of rank α on any infinite M⊆ω, and each finite number r≥2 of colors, there is a selector of bound at most d(α) on

\[
 r^B\times\operatorname{INC}(M),
\]

returning the increasing enumeration of an infinite homogeneous subset of the input infinite set. Here INC(M) is the Polish space of increasing enumerations of infinite subsets of M. The rank bound depends on α alone, uniformly in B, M, r.

We allow the rank-zero family {∅} for the recursion; its selector is the identity on the second coordinate, d(0)=1. For α>0 assume bounds for all smaller ranks. Put

\[
 \theta_\alpha=\max\{3,\sup_{\beta<\alpha}d(\beta)\}+1,
 \qquad \lambda_\alpha=\omega^{\theta_\alpha+1},
 \qquad d(\alpha)=\lambda_\alpha+3.
\]

All are countable, and λ is an infinite additively indecomposable limit ordinate strictly greater than θ+1. Every section B(n)={t:{n}∪t∈B and n<min t when t is nonempty} on M/n has rank <α, by the rank recursion of the source. Select and fix a lower-rank selector for each section and the prescribed finite r.

For input coloring p and infinite reservoir R, perform one update. Choose a=min R. In the tail R/a use the lower-rank selector for B(a), with the induced coloring p_a(t)=p({a}∪t), to obtain an infinite homogeneous tail R′. Read its color c from the unique B(a)-member initial in R′; this finite member is a continuous function of the increasing enumeration, since eventual finite prefix information identifies it. In the rank-zero case read p_a(∅). Return a,c,R′.

For a fixed a this update consists of continuous operations, the chosen lower-rank selector of bound <θ, and continuous reading of its color. The cases a=n form a countable clopen partition of the input state, and the lower-rank bounds have the common bound θ. For any coordinate value the preimage is the union over these cases of Δ⁰_θ sets, and so is its complement. A generous bound θ+1 thus works for the full update uniformly in a.

Starting from the original infinite set, repeat the update indefinitely keeping p unchanged. For each finite stage the state and all its previously emitted values are obtained by finitely many compositions of maps of bounds <λ. Additive indecomposability, and the preceding composition estimate, keep each such finite-stage bound strictly <λ. The joint two sequences (a_i) and (c_i) have bound at most λ: each coordinate is bounded below λ, and general clopen preimages (and their complements) are countable unions of finite cylinders' preimages, giving Σ⁰_λ both ways. This reasoning does not require one fixed lower bound to survive arbitrary countably many compositions.

Choose the least color occurring infinitely often among c_i, and enumerate the corresponding a_i. This last operation of taking an infinite constant-color subsequence has bound at most 3, as in Lemma 2.1 of [SchreierSeparation.md](SchreierSeparation.md): a fixed color's infinite occurrence is Π⁰₂, minimum choice and finite enumeration checks have Δ⁰₃ bound. Hence the whole selector has bound ≤λ+3=d(α).

It is indeed homogeneous. Whenever s∈B is contained in the chosen set, its first point is some selected a_i, and all its remaining points belong to the homogeneous reservoir R_{i+1} after that stage. Thus its color is c_i, the common selected color. This proves the lemma by transfinite recursion.

For the fixed ξ in our theorem, choose a single countable ordinal
\[
 \Theta=\sup_{\alpha\le\xi}d(\alpha).
\]
Every finite coloring of every fixed rank≤ξ barrier has its ordinary homogeneous-set selector on arbitrary infinite inputs with this common bound. We do not need a selector that takes the barrier itself as a variable.

## 3. Coding an arbitrarily high Borel bit by one front

Choose a countable ordinal γ>Θ+10 and a Σ⁰_γ-complete set P⊆2^ω (in particular P∉Δ⁰_{Θ+5}). Let b(x)=1_P(x).

Represent b by a countable, well-founded expression tree U of nested discrete limits of continuous binary functions. Explicitly each node τ represents a binary function b_τ; a nonterminal node has children τ^⌢n for n∈ω and
\[
 b_\tau(x)=\lim_{n\to\infty}b_{\tau^\frown n}(x)
\]
at every x, while each leaf represents a continuous binary function. Such a tree exists by the ordinary description of the Borel hierarchy: a Σ⁰_η set for η>1 is a countable union of sets of Π⁰-ranks <η. Its characteristic function is the increasing limit of the characteristics of the finite initial unions, each of some Π⁰-rank <η. Complement gives the dual construction. At rank 1 an open set is an increasing union of clopen finite unions, and the closed case is dual. Clopen leaves have continuous characteristic functions. Assign strictly smaller ordinals to children, starting at γ, which makes U well-founded. All the indicated discrete limits exist for every parameter x. The root function is b. Each leaf τ has a fixed finite prefix length l_τ sufficient to read its continuous bit, by compactness of Cantor space.

Identify the domain ω with D=2^{<ω} by a fixed bijection e:D→ω enumerating nodes in nondecreasing length. Write d(i)=|e^{-1}(i)|. Along any infinite increasing list of indices, d tends to infinity.

We define a front F on the index domain ω. Read the successive entries i₀<i₁<… of any infinite list from the start. Beginning at the root of U, each next entry i chooses child number i while a nonterminal expression node remains. There is no infinite traversal, by well-foundedness of U. Once leaf τ is reached, stop as soon as the depth d(i) of the most recent entry is at least l_τ; if necessary consume further entries until this happens. This deterministic stop always occurs and depends only on the integer entries, not on x. (Here the root is nonterminal; at least one entry is read.) Take F to be the family of the resulting terminal finite initial segments. This is a front by the deterministic stopping rule. It is not assumed to be a barrier.

If the corresponding binary-tree nodes of an f∈F form a chain, the terminal continuous bit b_τ(x) can be read from the longest node in the chain, for any full branch x extending it. Define this to be the front bit on such a tuple. It is independent of the extension x. The extra stopping condition on depth is what ensures this locality even when the Borel expression uses high coordinates.

## 4. Upgrading the front to an actual uniform barrier without losing branches

We need a barrier B on the **entire index domain** with the property that each of its members extends a member of F as an initial segment. Passing to an uncontrolled infinite subdomain of the binary tree would not suffice, since it could eliminate some full branches x; the following stretching argument avoids this.

Let L be the tree of initial segments of elements of F, viewed as a family of finite subsets of ω including the empty set. It is compact as a subspace of 2^ω, consisting exclusively of finite sets. A finite limit of initial segments still lies in L: its finite list is eventually an initial segment of the approximating sets. An infinite limit would have every finite initial segment in L, giving an infinite branch, which contradicts the front stopping property. These facts establish closure in the compact space 2^ω.

Take the hereditary closure L₀={s:s⊆t for some t∈L}. It is compact as the projection of the closed subset relation with the compact second coordinate L, and contains only finite sets. Now take its spreading hull

\[
 K=\{\{s_0<\cdots<s_{k-1}\}:
       \exists\{t_0<\cdots<t_{k-1}\}\in L_0\ 
       \forall i<k\ (t_i\le s_i)\},
\]
including the empty set. It is hereditary and spreading (increasing any coordinates preserves membership), with L⊆K. It is still compact and consists of finite sets. Indeed finite limits remain in K by hereditariness and matching the finite initial segment. If an infinite set A={a₀<a₁<…} were a limit of members of K, every finite initial segment of A would have a witness in L₀ with its i-th coordinate at most a_i. For each fixed coordinate i there are only finitely many possibilities. Diagonal selection from witnesses for increasing lengths yields an infinite strictly increasing sequence t, every finite initial segment of which belongs to L₀ by hereditariness. Compactness of L₀ would place the infinite set enumerated by t in L₀, contradiction. Thus K is closed. In particular its initial-segment tree is well-founded of countable rank.

Choose a uniform barrier C on ω of rank η strictly above both ξ and the rank of K. Color its members according to membership in K. By the Nash–Williams theorem there is an infinite M⊆ω on which this coloring is homogeneous. Its color cannot be membership in K: in that event the entire initial-segment tree of C restricted to M would be a subtree of K (by hereditariness), while the rank of that tree is η by uniformity. Hence
\[
                         C\upharpoonright M\cap K=\varnothing.
\]

Let m:ω→M be the increasing bijection, and define
\[
 B=\{m^{-1}[s]:s\in C\upharpoonright M\}.
\]
It is a uniform barrier on the whole original index domain ω of rank η, by order-isomorphism with the restricted uniform barrier. For any infinite A⊆ω, let f∈F be its initial front member and s∈C restricted to M be the initial barrier member of m[A]. Since m(i)≥i, spreading gives m[f]∈K. The sets s and m[f] are initial segments of the same infinite list. As s∉K and K is hereditary, s cannot be an initial segment of m[f] (including equality). Thus m[f] is a proper initial segment of s. Pulling back, the B-initial member of A extends f. Every individual member of B can itself be extended to an infinite list, so the same shows that each B-member extends a unique F-member.

This stretching changes the barrier, not the underlying binary-tree domain or its branches. In particular it leaves available every original B_x={x↾d:d∈ω} under the enumeration e.

## 5. The high-rank binary barrier coloring

Define a fixed binary coloring π of B. For a B-member whose corresponding nodes in D are a chain, give it the front bit of its unique F-initial segment defined in §3. On non-chain B-members put color zero. The chain bit is genuinely defined from those finite nodes only, by the stopping condition and the front-to-barrier inclusion.

We claim that for every x and every infinite π-homogeneous subset H of the branch B_x, the π-color of H is **exactly b(x)**. Let it be v. Every infinite increasing sequence drawn from e[H] has an F-member as initial segment, and its B-initial member extends that F-member. The latter has π-value v, so the front bit on every such infinite sequence is v.

Use induction down the well-founded expression tree. At any state τ reached by a finite valid history of child indices from e[H], we have that for every infinite continuation in the tail the eventual front bit is v. If τ is a leaf, this means its leaf value b_τ(x)=v, as any additional waiting leaves the expression node unchanged. If τ is internal, for each i∈e[H] later than the history, choosing i as next entry reaches child τ^⌢i with the same property. By well-founded induction b_{τ^⌢i}(x)=v for all these infinitely many, unbounded i. Taking the pointwise discrete limit gives b_τ(x)=v. At the root this proves the claim.

Consequently, from any assignment x↦H_x of infinite π-homogeneous subsets inside the respective full branches, one can read b(x) as the π-color of the first B-member of e[H_x]. This first-member reading is continuous on the increasing enumeration space, and the branch map is continuous. Thus no such selector can have coordinate bound ≤Θ+5, since P is not Δ⁰_{Θ+5}.

## 6. Construction of the ideal and conclusion

Let K_ε' (ε=0,1) consist of all subsets X of ω for which every B-member contained in X has π-color ε. These are compact hereditary families, including finite sets satisfying the stated monochromatic condition; singletons are covered by their union. Let I be the ideal generated by K'_0∪K'_1. Exactly as in §5 of [SchreierSeparation.md](SchreierSeparation.md), it is hereditary, contains Fin, is closed under finite unions, and is Fσ by compactness of fixed finite unions. It is tall by Nash–Williams, since every infinite subset contains an infinite π-homogeneous subset. Every π-homogeneous set lies in I.

Fix any barrier C₀ on ω of rank ≤ξ, any finite r≥2, and any coloring p:C₀→r. Suppose that every infinite homogeneous set for p belongs to I. Apply the uniformly bounded ordinary Ramsey selector from §2 to p with the infinite input e[B_x] for each x. The map x↦ its selected increasing sequence H_x has coordinate bound ≤Θ (the map into input branch enumerations is continuous). Note that the selector is for the **fixed global barrier C₀**, with varying infinite input e[B_x]; no uniformity in a variable induced barrier is being assumed.

By supposition H_x admits a finite π-homogeneous cover. The compact finite-cover extraction of Lemma 2.2 in [SchreierSeparation.md](SchreierSeparation.md) works unchanged for any fixed barrier B: a proposed labeling of the positions of an increasing enumeration into finitely many classes must satisfy one clopen test for every finite set of positions (membership in the fixed B and the specified fixed π-color). The corresponding closed relation is projected from a compact finite-label space, the least feasible pair and least labeling are chosen as there, and an infinite label is extracted. It has the same finite coordinate bound 5 for maps on increasing enumerations. Composing gives a selector of bound at most Θ+5 of an infinite π-homogeneous branch subset for every x. This contradicts §5.

Therefore there exists an infinite I-positive homogeneous set for p. This holds for every barrier of rank ≤ξ, every finite r, and every such p. It also proves properness of I (use, for instance, a constant coloring on the rank-one barrier; if the entire domain were in I, there would be no positive sets). On the other hand the explicit uniform barrier B has rank η>ξ, and the coloring π has all its homogeneous sets in I. The theorem follows.

## 7. Context and limitations

The source's global Question 5.21 asks separation of all finite arities from the non-hereditary Nash–Williams property; this extension separates every bounded countable interval of barrier ranks from that property. The explicit Schreier witness for the original question remains the sharper finite-arity witness in the companion proof. The ordinary uniform-selector existence used in the source's Lemma 4.28 is due to Grebík–Uzcátegui; §2 supplies the bounded-rank uniform **complexity estimate**, needed for this construction. The relationship between compact tall families, selectors and barriers was also studied by Pelayo Gómez, [arXiv:2607.12099v1, §6](https://arxiv.org/pdf/2607.12099v1), in connection with the hereditary Borel Ramsey ideal problem. The construction above instead uses rank-bounded non-hereditary selection and a high Borel bit, with a concrete bad barrier coloring. The earlier Grebík–Vidnyánszky Fσ ideal without any Borel selector yields the global Nash–Williams property, so it is not a counterexample to stabilization at bounded rank.

The primary sources and arXiv revisions, indexed public searches by authors/title and terms (including indexed AI-math archives), and the repository were checked on 31 December 2026; no matching non-hereditary bounded-rank separation was located. Direct exhaustive WRS/Hexagon review was unavailable. This is a paper-proof candidate, not a claim of formal or peer-reviewed verification. No separation of **successive** global ranks, exact optimal bad rank, or hereditary rank hierarchy is claimed.