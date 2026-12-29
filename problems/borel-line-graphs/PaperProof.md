# Countable Borel coloring with two forbidden induced structures

**Status (2026-12-29).** Complete AI-assisted candidate paper proof; independently checked mathematically within the research team, not Lean-formalized or externally peer reviewed. Priority beyond the searches below is not established.

## 1. The question and the result

Anderson and Bernshteyn, *Borel line graphs*, J. Symbolic Logic **91** (2026), 891–912, [DOI 10.1017/jsl.2024.50](https://doi.org/10.1017/jsl.2024.50), [arXiv:2310.07893v3](https://arxiv.org/abs/2310.07893v3), ask immediately following Corollary 1.6 whether the conclusion of that corollary (countable Borel colorability) can be obtained by retaining only some of the nine finite Beineke exclusions, in addition to excluding a Borel induced copy of their graph `K_0`. We prove that just the claw and the five-vertex complete graph minus an edge are sufficient. The method also gives a more general induced-obstruction theorem that need not involve abstract line graphs.

Throughout, graphs are simple, X is a standard Borel space, and a Borel graph on X is locally countable if every neighborhood is countable. Write `K_0` for the graph on Cantor space whose edges are exactly pairs of distinct eventually equal sequences. The countably infinite star `K_{1,ω}` consists of a center joined to countably infinitely many mutually nonadjacent leaves.

**Theorem.** For any fixed integer p ≥ 2, let G be a locally countable Borel graph without induced copies of either `K_{1,ω}` or `K_{p+2}−e` (a complete graph on p+2 vertices with one edge removed). Then
[
\chi_B(G)\leq\aleph_0
\quad\Longleftrightarrow\quad
G\text{ contains no Borel induced copy of }\mathbb K_0.
]

**Corollary.** For every pair of finite integers m,p ≥ 2, the same conclusion holds for locally countable graphs with no induced `K_{1,m}` or `K_{p+2}−e`. In particular m=p=3 gives an affirmative answer to the question after Anderson–Bernshteyn Corollary 1.6: the seven other finite exclusions may all be dropped. The theorem has no uniform finite bound on the size of an independent neighborhood; the disjoint union of finite stars of unbounded degrees illustrates the difference in hypotheses. We do not claim that the pair of finite exclusions is minimal.

## 2. Infinite maximal cliques

For any p-element clique t put
[
 C(t)=\{x\in X:\ \forall z\in t\ (x=z\ \text{or}\ xGz)\}.
]
Two nonadjacent elements of C(t) must be outside t, so they and t would induce `K_{p+2}−e`. Consequently C(t) is a clique. It is maximal since every vertex that can be added to it meets the defining condition for C(t). Every maximal clique with at least p elements is C(t) for any p-element subset t of it. In particular an infinite clique lies in a unique maximal clique. Two distinct infinite maximal cliques intersect in fewer than p vertices. If u is exterior to an infinite maximal clique C, it has fewer than p neighbors in C: p such neighbors would form a clique t⊂C and imply u∈C(t)=C.

Let 𝒞 be the family of infinite maximal cliques. **Every vertex belongs to only finitely many members of 𝒞.** To prove this, suppose v belongs to infinitely many such cliques. By choice pick a countably infinite distinct family ℱ₀ of them. We recursively maintain an infinite family ℱᵢ of candidate cliques through v, none containing any previously selected leaf xⱼ (j<i). Pick Cᵢ∈ℱᵢ. At most p−1 points of Cᵢ are members of all but finitely many cliques of ℱᵢ∖{Cᵢ}: otherwise p such points, after omitting the union of their finitely many exception sets, belong together to a distinct clique, contradicting the intersection bound. Each earlier xⱼ is exterior to Cᵢ and thus adjacent to at most p−1 of its vertices. Choose xᵢ from Cᵢ avoiding v, previously selected leaves, their neighbors and the finitely many points just described. The remaining family of cliques in ℱᵢ∖{Cᵢ} not containing xᵢ is infinite; use it as ℱᵢ₊₁. This gives a countably infinite independent subset of the G-neighborhood of v, impossible.

If the stronger finite exclusion `K_{1,m}` is assumed, one obtains the uniform bound m−1 directly. Given m distinct infinite maximal cliques through v, choose one leaf in each outside all the other cliques and not adjacent to previously chosen leaves. This is possible by the finite intersection and exterior-neighbor bounds.

## 3. Locally finite residual

Let H⊆G consist of all edges whose endpoints are in a common member of 𝒞. Then G∖H is locally finite. Indeed if v had infinitely many residual neighbors, Ramsey's theorem on a countably infinite set of such neighbors gives either an infinite independent set, contradicting the star exclusion, or an infinite clique B. In the latter case B∪{v} is an infinite clique and is contained in an infinite maximal clique by Section 2. Every edge v–b with b∈B would belong to H, a contradiction. This includes vertices with no infinite clique incidences.

## 4. A Borel space of clique incidences

It matters that the cliques are intrinsically named by finite tuples and are not assumed to form a Borel quotient in advance.

Use Lusin–Novikov to fix partial Borel functions enumerating the G-neighborhood of each vertex v, and add a function naming v itself. Enumerate all ordered p-tuples obtained from these functions by natural indices. For each v keep only tuples t with distinct pairwise adjacent coordinates, v∈C(t), and C(t) infinite. Every C∈𝒞 containing v is represented, because a p-tuple from C occurs in the closed neighborhood enumeration of v. Each kept tuple conversely names such a C.

All tests just described are Borel. Membership in C(t) is a finite test. The set C(t) is contained in the closed neighborhood of the first tuple point, so infinitude is expressed by the existence, for every natural k, of k distinct enumerated points in C(t). Equality of two named cliques is Borel: a point in their symmetric difference must occur in one of the two enumerated closed neighborhoods, and membership in each clique is a finite test. Thus we may retain only the least index for each distinct infinite clique named at v.

This gives a Borel subset Z⊆X×ω, a map π:Z→X, π(v,i)=v, and a named actual clique C_z for each z∈Z. For each v the fiber π⁻¹(v) is finite (by Section 2), with exactly one incidence for each C∈𝒞 containing v. Put
[
 z\ E\ z'\quad\Longleftrightarrow\quad C_z=C_{z'}.
]
Then E is a countable Borel equivalence relation: each clique is countable, and each vertex provides exactly one incidence in its class. The edge relation H is Borel because for distinct v,w one tests whether w∈C_z for some z over v, using the countable index enumeration. The residual is therefore Borel as well.

## 5. No K₀ implies smoothness of the incidence relation

We use the separation lemma of Anderson–Bernshteyn (Lemma 3.10 in arXiv v3 and the journal article, derived from the E₀ dichotomy and Miller's Mycielski-type theorem). In its form needed here, if E is a nonsmooth Borel equivalence relation on standard Borel Z and R is Borel with E restricted to every section R(z) smooth, there is a Borel injection ρ:2^ω→Z that sends E₀-related pairs to E-related pairs and non-E₀-related pairs outside R.

Set R(z,z') if π(z)=π(z') or π(z)Gπ(z'). Each section is countable: the image vertices are in a closed countable G-neighborhood, and all projection fibers are finite. Hence the restriction of E to every section is smooth. If E were nonsmooth, apply the cited lemma. For distinct α E₀ β, the incidences ρ(α),ρ(β) are distinct and name the same clique; since there is just one incidence per vertex in that clique, πρ(α)≠πρ(β) and their projected vertices are adjacent. For α not E₀-related to β, avoidance of R gives distinct nonadjacent vertices. Therefore π∘ρ is a Borel injective induced embedding of K₀ into G, with Borel image by Lusin–Souslin. It contradicts the assumed exclusion. Thus E is smooth.

## 6. Color the clique edges and residual edges

Choose a Borel map r:Z→2^ω reducing E to equality. Its fibers are countable, so Lusin–Novikov decomposes the inverse relation into countably many partial Borel functions. Give an incidence z the natural number k(z) equal to the least index of a function taking r(z) to z. This is Borel and is injective on each E-class.

For a vertex v, the finite family of reals r(z) with π(z)=v is pairwise distinct, by uniqueness of naming. Let ℓ(v) be the least integer length that distinguishes their binary prefixes (take 0 for at most one incidence). Give v the color consisting of ℓ(v) and the finite list
[
 (r(z)\!\upharpoonright\!\ell(v),\ k(z)),\qquad \pi(z)=v,
]
sorted by prefix. This is a Borel map into a countable set; finite fibers and countable-index enumeration justify every operation, including the empty list. If distinct v,w share C∈𝒞, their incidences for C have equal r-values. Equal colors would make the lengths and matching prefix entries agree, hence make their k-values equal, contradicting injectivity on the E-class for C. Thus this is a proper countable coloring of H.

For the locally finite Borel graph G∖H, fix a countable basis of a compatible Polish topology on X. Assign to v the least basis index whose open set contains v but none of its residual neighbors. Such a basis element exists by finite degree and the Hausdorff property. Testing its validity is Borel by the countable Borel neighborhood enumeration. Two residual neighbors cannot get the same index. The pair of the two countable colors is a proper Borel coloring of G.

Conversely, a countable Borel coloring would restrict along any Borel induced embedding of K₀ to a countable Borel coloring of K₀. Every color class there is a partial transversal of E₀; choosing the unique point of least attained color in each class would give a Borel selector, impossible by nonsmoothness of E₀. This proves the theorem.

## 7. Scope and a necessary exclusion

At p=m=3 the two finite graphs are the claw and K₅−e, which occur among the nine Beineke graphs in Figure 1 of the source. This establishes the requested weakening, not a characterization of abstract line graphs.

The K₅−e exclusion alone is insufficient, even together with K₀. To see this take the standard KST graph G₀ on 2^ω: choose s_n∈2^n so that every finite binary word is an initial segment of some s_n, and put edges between s_n0⌢α and s_n1⌢α for α∈2^ω. The graph is Fσ, locally countable and triangle-free (an edge changes exactly one coordinate, so three vertices cannot be pairwise adjacent). It excludes K₅−e and K₀. A Borel independent set is meager: if it were nonmeager, it would be comeager in some basic cylinder [t]. Select n with s_n extending t. The two sections given by s_n0⌢α and s_n1⌢α are then comeager, so they intersect, violating independence. Countably many such sets cannot cover 2^ω. Hence χ_B(G₀)>ℵ₀. See Kechris–Solecki–Todorcevic, *Borel chromatic numbers*, Adv. Math. 141 (1999), 1–44. No claim about the claw-only sufficiency question is made here.

## 8. Prior work and verification

The original question is explicit in the final journal version (published online in 2024, assigned to the 2026 volume). Earlier graph-structural work such as Lai–Šoltés, *Line graphs and forbidden induced subgraphs*, J. Combin. Theory Ser. B 82 (2001), 38–55, [DOI 10.1006/jctb.2000.2019](https://doi.org/10.1006/jctb.2000.2019), establishes finite minimum-degree obstruction reductions; it is not a claim here that those reductions are new. The present argument instead uses finite incidence of infinite maximal cliques, the residual local finiteness, and smoothness via the cited general Borel separation lemma. It treats arbitrary p and the countably infinite-star exclusion, and gives one complete candidate answer to the source question.

Exact repository searches and targeted searches of arXiv, publisher pages, and publicly indexed Hexagon/WRS/aiXiv results did not locate this two-obstruction theorem. Direct exhaustive searches of private or incompletely indexed corpora were not available. The original question, the two named Beineke graphs, and the exact hypothesis of Lemma 3.10 were cross-checked against the primary source. The incidence representation and the countably infinite-star extension were reviewed independently within the AI research team. No Lean proof, human referee report, or conclusive novelty claim is supplied.

