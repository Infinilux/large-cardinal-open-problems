# Wide-tree specialization need not have Cohen subextensions for its new reals

**Source.** Corey Bacal Switzer, [*The Special Tree Number*, arXiv:2203.04186v3](https://arxiv.org/pdf/2203.04186v3#page=11), §3, Question 3 (PDF page 11, immediately after Corollary 3.8). Published as *Fundamenta Mathematicae* 262 (2023), 129–151, [DOI:10.4064/fm180-1-2023](https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/online/114999/the-special-tree-number). The question asks whether every newly added countable set of ordinals in a finite-condition specializing extension of a generalized Aronszajn tree of uncountable width belongs to a Cohen subextension. The author conjectures an affirmative answer. We give a negative answer in ZFC, without any supplemental set-theoretic hypothesis.

We use the preprint's §2 meaning of **generalized Aronszajn tree**: a tree of height ω₁ without a cofinal branch, with no bound on its level sizes. The poset P(T) is the set of finite partial functions T → ω that are injective on chains, ordered by reverse inclusion (the original paper's poset, not a special variant). The tree we use is normal, rooted, and already special; the question places no nonspecialness assumption on T. It has width exactly 2^ℵ₀, which under CH is ℵ₁.

## 1. An explicit generalized Aronszajn tree

Work in a ground model V of ZFC. Fix a rooted normal special Aronszajn tree A with countable levels, and a map c:A → ω injective on chains. The existence of such a tree in ZFC is standard.

Start T with the full binary tree B=2^{<ω}, ordered by initial segment; its root is the empty sequence. For each b∈(2^ω)^V attach a disjoint copy A_b of A, identifying the root t_b of that copy with a node just above every b↾k (k<ω). There are no further comparabilities between different copies. In detail, T=B ⊔ ⋃_{b∈(2^ω)^V}({b}×A) as a disjoint union; the order on a copy is the order of A, and a node s∈B precedes (b,a) exactly when s is an initial segment of b. Thus the height of (b,a) is ω+ht_A(a).

This is a rooted tree of height ω₁: the strict predecessors of (b,a) consist in order of the finite prefixes of b followed by the well-ordered predecessors of a in A. Every node has an extension to every higher level below ω₁. Distinct nodes of limit height have distinct predecessor sets: this is immediate between copies, and follows from normality of A within one copy. Consequently T is normal in the source's sense. Its ω-th level is the set of all t_b and has size 2^ℵ₀, and no level has size greater than 2^ℵ₀.

The tree is special. Give s∈B the even color 2|s| and (b,a) the odd color 2c(a)+1. Comparable distinct nodes have distinct colors: this follows from strict increase of length on the binary trunk, from the choice of c within a copy, and from parity when one node is in B and one is in a copy. In particular T has no cofinal branch. This verifies all source hypotheses.

## 2. A real added by the specializing forcing

Let G⊆P(T) be generic over V and g=⋃G. A finite condition can always be extended to put a specified node into its domain by choosing a fresh color, so g:T→ω is a total specializing function. Let

    h = g restricted to B.

By a fixed enumeration of the countable set B this is an element of ω^ω, and it can also be coded by a subset of ω. We show that the real h itself codes a meager set containing all ground-model binary reals.

In V[h], for n∈ω define

    E_n = {x∈2^ω : for every k<ω, h(x↾k)≠n}.

This is a closed set, since membership of a given finite prefix in the set of nodes of color n is a finite test. We prove it is nowhere dense.

Fix a finite binary string t, a color n and a condition p∈P(T). We produce an extension of p forcing that some nonempty basic cylinder [s]⊆[t] is disjoint from E_n.

* If p already colors a node of B comparable with t by n, then that node and t are compatible finite strings. Take s to be the longer of the two strings. Every element of [s] has a prefix colored n, so p itself forces [s]∩E_n=∅.
* Otherwise, all binary nodes to which p assigns n are incomparable with t. Each node outside B to which p assigns n belongs to one of finitely many copies A_b. Choose a finite extension s of t, of length greater than the lengths of all binary nodes in dom(p), which is not a prefix of any of those finitely many b's. Such an s exists because a binary cylinder has arbitrarily many pairwise disjoint smaller cylinders. Thus s is fresh and incomparable with every point of p's domain assigned n. The finite function q=p∪{(s,n)} is a legitimate stronger condition and forces [s]∩E_n=∅.

The set of conditions witnessing such a smaller cylinder is dense for every n and t. Genericity therefore makes 2^ω∖E_n open dense for all n. This conclusion is determined by the real h (quantifying only over finite strings and natural numbers). Hence it holds already in V[h].

Now fix any b∈(2^ω)^V. Its attached node t_b receives a natural number n=g(t_b). Every finite prefix b↾k is strictly below t_b, so injectivity of g on chains gives h(b↾k)≠n for every k. Thus b∈E_n. Although we used g to identify the omitted n, the existential assertion that such an n exists for a specified ground-model b depends only on b and h, and is absolute between V[h] and V[G]. We have proved in V[h] that

    (2^ω)^V ⊆ ⋃_{n<ω} E_n,

where every E_n is closed nowhere dense. In particular h is not a ground-model real, by the Baire category theorem in V.

## 3. No Cohen subextension contains h

Here we include the relevant category-preservation argument rather than assuming that a real added by one σ-centered poset cannot be added by another.

**Fact.** For every set I, forcing Add(ω,I) of finite binary conditions on I×ω preserves the nonmeagerness of (2^ω)^V in 2^ω.

First consider a countable I. The Cohen poset is then countable. Suppose a condition p forces that the old real set is covered by a sequence of closed nowhere dense subsets named F_n. For every q≤p and n define in V

    B_{q,n} = {x∈(2^ω)^V : q forces the ground-model x to belong to F_n}.

Each B_{q,n} is closed in the ground-model topology: if x is in its closure, take a sequence of ground-model points in B_{q,n} converging to x; q forces every one of those points to lie in F_n and forces F_n closed, so q forces x∈F_n. Also B_{q,n} has empty interior. If it contained a nonempty basic cylinder from V, q would force F_n to contain the countable dense set of ground-model eventually constant sequences in that cylinder, and hence by closedness the whole cylinder, contradicting q⊩“F_n nowhere dense.” Finally every x∈(2^ω)^V lies in some B_{q,n}, since p forces x to lie in one of the F_n and an extension of p can decide a witnessing n. This gives a countable union of closed nowhere dense sets covering the whole Cantor space in V, impossible.

For arbitrary I, any countable sequence of closed-set codes can be read from countably many Cohen coordinates. Indeed each of the countably many bits of real codes has a countable deciding maximal antichain by the ccc of Add(ω,I), and the supports of conditions are finite. Take the union of all these supports to obtain a countable J⊆I in V. All the codes belong to the extension by Add(ω,J). Closedness, nowhere denseness and membership of ground-model points for those codes are absolute between that intermediate model and the full extension. Therefore a witness to meagerness in the full extension would yield such a witness after countably many Cohen coordinates, which was ruled out above. This proves the fact. (It covers a single Cohen real as a special case.)

Suppose now that there were a Cohen subextension V[K] of V[G] containing h, where K is V-generic for any Cohen forcing Add(ω,I). The same closed sets E_n defined from h exist in V[K]; their nowhere denseness is absolute, as is the assertion that each fixed old real b belongs to some E_n. Hence in V[K] the ground-model real set would be meager, contradicting the fact just proved.

Thus h, a real added by the original poset P(T), is in no Cohen subextension at all. Its standard code as a countable subset of ω gives literally a counterexample to Question 3. This is a ZFC counterexample for the source's unrestricted-width trees, not a counterexample to Corollary 3.8 concerning countable levels. ∎

## 3.1. A cardinal-invariant refinement

The construction needs only a nonmeager ground-model set D of branches, rather than all ground-model reals. Choose D of size non(𝓜), and enlarge it by a countable dense subset of 2^ω to ensure that each finite binary string extends to some branch in D. Attach copies of A just for b∈D. The normal rooted tree now has width exactly non(𝓜), and the same density argument yields D⊆⋃ₙEₙ in V[h]. The countable Cohen preservation argument of §3 applies unchanged to any nonmeager ground-model D: the closed nowhere dense sets B_{q,n} would cover D in V, an impossibility. The arbitrary-I argument again reduces to countably many coordinates. Hence the non-Cohen conclusion still holds. In particular, in models with non(𝓜)=ℵ₁<2^ℵ₀ the tree can have width ℵ₁ as well. This is a refinement of the same counterexample, not another question counted as solved.

## 4. Supplement: the exact σ-centeredness criterion (source Question 1)

This is an auxiliary result included to clarify the nature of the counterexample, not a second high-priority result in the project count. It is independent of the forcing/category argument above.

For an arbitrary tree T, let P(T) again be all finite partial maps to ω injective on chains. Then

    P(T) is σ-centered  ⇔  T is special and |T|≤2^ℵ₀.

**Necessity.** If P(T)=⋃_{n<ω}C_n with each C_n centered, then each union f_n=⋃C_n is a well-defined partial function injective on chains. (Any two conditions in C_n are compatible, which enforces agreement on their common domain and prohibits equal values at comparable distinct nodes.) For each n the fiber f_n^{-1}(0) is an antichain. Their union covers T because every singleton condition assigning value 0 belongs to some C_n. Thus T is special.

For t∈T put I(t)={n<ω:f_n(t)=0}. If t≠u, then the finite function with t colored 0 and u colored 1 is a condition regardless of their comparability. Pick a center C_n containing that condition. Now n∈I(t) and n∉I(u). Hence t↦I(t) is injective, so |T|≤2^ℵ₀.

**Sufficiency.** Fix a specializing function c:T→ω and an injective node code r:T→2^ω. For each t∈T and k<ω define a_t(k)=r(v) if there exists v≤_T t with c(v)=k, and set a_t(k)=* otherwise. The choice of v is unique because the predecessors, with t, form a chain. Set z_t=(c(t),a_t) in the second-countable Hausdorff space

    Z = ω_discrete × (2^ω ⊔ {*})^ω,

where * is an isolated extra point. The map t↦z_t is injective: nodes of different c-colors are distinguished by the first coordinate and nodes of the same color k by their kth code a_t(k)=r(t).

For any t, a basic neighborhood of z_t fixing the first coordinate to c(t) pulls back to an antichain. For incomparable t,u we can additionally choose neighborhoods U of z_t and W of z_u such that every point of T represented in U is incomparable with every point represented in W. To see this, let k=c(t), l=c(u). The two values a_t(k)=r(t) and a_u(k) are distinct, since t is not a predecessor of u. Separate these coordinate values by disjoint open sets in 2^ω⊔{*}; then if x is represented in U and y in W, with c(x)=k, we have a_x(k)≠a_y(k), so x≤y is impossible. In the opposite direction similarly separate a_t(l) from a_u(l)=r(u), ruling out y≤x. These finitely many open restrictions may be imposed simultaneously.

Given any finite condition p, choose a basic neighborhood U_t of z_t for each t∈dom(p), such that:
1. It fixes c(t) in the first coordinate;
2. The finitely many U_t are pairwise disjoint (possible by injectivity and the Hausdorff property);
3. For each pair t,u with p(t)=p(u), it incorporates the two coordinate separations above. Such distinct t,u must be incomparable by validity of p.

This is possible by finitely many intersections and refinement to basic open neighborhoods. The sets V_t={x∈T:z_x∈U_t} are pairwise disjoint; each V_t is an antichain, and when p(t)=p(u) their union is an antichain. The partial function f sending all x∈V_t to p(t), for each t∈dom(p), is therefore well-defined and injective on chains, and extends p.

There are only countably many finite lists of basic open subsets of Z with associated natural-number labels. Each such list defining a legitimate partial specializing function as above gives a centered class consisting of all its finite subfunctions. These countably many classes cover P(T) by the construction for arbitrary p, proving sufficiency. ∎

The cardinality restriction matters because the source's tree definition lacks a bound on width. For example, replacing 2^{<ω} in the earlier idea by a common root with more than 2^ℵ₀ many copies of a normal special Aronszajn tree above its immediate successors yields a normal rooted special tree of height ω₁ whose poset is not σ-centered. For trees of cardinality at most the continuum, including the explicit counterexample of §§1–3, the simpler criterion P(T) σ-centered iff T special holds exactly.

## 5. Provenance and limitations

- Exact source question numbers refer to arXiv:2203.04186v3, released 9 January 2023. The bibliographic record confirms the 2023 journal publication; the paywalled journal PDF was not inspected.
- The original Corollary 3.8's countable-level positive result is unaffected. The counterexample uses uncountable width, and even works with width ℵ₁ when CH holds.
- Mildenberger–Shelah, *Specializing Aronszajn Trees with Strong Axiom A and Halving* (2019), Theorem 1.4(e), already gives a different specializing creature forcing that makes old reals meager. It is not the ordinary finite-condition P(T) of the question; the construction here uses that exact poset.
- The standard specializing poset, ordinary existence of normal special Aronszajn trees, and the category-preservation argument for Cohen forcing are not claimed new. The proposed new use is a binary trunk with all old branches realized one level above, forcing one real to encode an old-real meager cover.
- A bounded check on 2026-12-29 of the source's versions, later work citing its specializing-force theorem (e.g. Switzer, *Variants of Baumgartner's Axiom for Lipschitz Functions on Baire and Cantor Space*, arXiv:2510.07917), targeted literature/web searches, the Hexagon catalog (queries Switzer, special tree number, specializing forcing, 2203.04186, sigma-centered and Y-c.c.; no matching works), and the project tree revealed no earlier exact answers to source Questions 1 and 3. This does not establish a universal priority claim.
- Questions 2 and 4–8 are not settled by this argument. The proof was independently cross-checked internally, including the original source hypotheses, all density and absoluteness steps, and the auxiliary characterization. No claim of external peer review or Lean verification is made.
