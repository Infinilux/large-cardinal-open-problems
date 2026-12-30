# Forcing with copies of every finite Henson graph is equivalent to σ-closed forcing

**Status:** Complete paper proof for Problem 86, pending independent external review. This answers Problem 86 affirmatively in Osvaldo Guzmán and Stevo Todorcevic, *Forcing with copies of the Rado and Henson graphs*, Annals of Pure and Applied Logic **174** (2023), 103286, [doi:10.1016/j.apal.2023.103286](https://doi.org/10.1016/j.apal.2023.103286), [author-hosted published PDF, §7, p. 31](https://www.matmor.unam.mx/~oguzman/Rado%20and%20Henson.pdf#page=31). Their Theorem 84 proves the p=3 forcing-equivalence case. Their conjectural extension in Problem 86 asks about every finite p>3; Campero-Arena–Guzmán-González–Hrušák–Meza-Alcántara still identify that range as unresolved in [Fund. Math. 272 (2026), §1, p. 4](https://www.matmor.unam.mx/~oguzman/ForcingPropertiesQuotients.pdf#page=4). The new step is a master graph that resurrects a prescribed finite subgraph for every p, in place of the triangle-free neighborhood matching used in their Proposition 76. Problem 87 (possible inequivalence of different p) is not addressed.

**Theorem.** For every integer p≥3, let H_p be the generic K_p-free graph. The inclusion poset of induced copies of H_p in itself has the same regular-open completion as a σ-closed forcing. Its positive quotient by the ideal of H_p-free subsets has a winning strategy for Nonempty in the descending-condition game, but that actual quotient is not σ-closed.

Here a subset is H_p-free if it contains no induced copy of H_p, not merely if it omits a finite clique.

## 1. Quotient presentation

Write H=H_p and I={Z⊆H : no induced copy of H is contained in Z}. The indivisibility of H, proved for every p≥3 by [El-Zahar and Sauer, J. Combin. Theory Ser. B 47 (1989), 162–170](https://www.sciencedirect.com/science/article/pii/0095895689900178), makes I an ideal: a copy in the union of two I-small sets would have a copy in one of its two pieces. Finite sets and every individual neighborhood N_H(v) are in I. The latter contains no K_(p−1), because H is K_p-free, while H itself contains K_(p−1).

Use P=(P(H)/I)^+, identifying a representative A's class by [A]. In the inclusion poset of copies, A and B are compatible exactly when A∩B contains a copy. Its separative preorder is A≤_sep B iff A\B∈I. Indeed, when A\B is small, any copy in A intersects B positively and so has a subcopy there; when A\B is positive, it contains a copy incompatible with B. Consequently A↦[A] identifies the separative quotient of the copy poset with a dense subset of P. This gives an isomorphism of regular-open completions, not just a comparison of extensions.

We use the standard one-point extension characterization of H: every disjoint pair S,T of finite vertex sets with S containing no K_(p−1) has a fresh vertex adjacent to all of S and none of T. In particular, H is universal for countable K_p-free graphs, also over a specified embedding of a finite induced subgraph. To see the relative form, enumerate the remaining vertices and embed one at a time. The previously embedded neighbors of the next vertex cannot contain a K_(p−1); the characterization supplies each new image.

## 2. Resurrecting arbitrary finite anchors

**Lemma.** If B⊆H is an induced copy and F⊆B is finite, there is an induced copy A⊆B such that for every induced copy C⊆A there is an induced copy D⊆B containing F with D\C∈I.

**Proof.** Construct a countable graph M. Start with the actual labeled graph F and an abstract copy A₀ of H, disjoint from F, and put no edges between them.

For every induced embedding u:F→A₀, put

    Z_u = {y∈A₀\u[F] : y has no neighbor in u[F]},
    W_u = A₀\(u[F]∪Z_u).

For this u, introduce a new vertex (u,x) for every x∈W_u, with all new vertices distinct. Place edges according to the following rules:

- Between (u,x) and (u,x′), use the adjacency of x and x′ in A₀.
- Between (u,x) and f∈F, use the adjacency of x and u(f) in A₀.
- Between (u,x) and y∈A₀, put an edge exactly when y∈Z_u and x is adjacent to y in A₀.
- Between clones with different first coordinates, put no edges.

There are countably many u because F is finite. For each u the subgraph on F∪Z_u∪{(u,x):x∈W_u} is an induced copy of A₀, by replacing u(f) by f and x∈W_u by (u,x), and leaving Z_u unchanged. The restriction to F∪Z_u agrees with the initial graph, precisely because Z_u has no edges to u[F] in A₀.

The whole graph M is K_p-free. A clique using no clone lies wholly in F or in A₀. A clique using a clone has all its clones in a single u-group. Its base vertices, if any, are in Z_u since each is adjacent to a clone. The entire clique is therefore contained in the displayed induced copy for u and cannot have size p.

Embed M into B by an induced embedding fixing F, using the relative universality above. Let A be the image of its A₀, and identify all the labels with their images. Given C⊆A with C≅H, choose an induced embedding u:F→C. Inside the subgraph for u, take the image D of C under the indicated copy map. It is an induced copy and contains F since u[F]⊆C. All vertices of C with no neighbor in u[F] and outside u[F] stayed in C. Every new vertex of D is either in F or a clone with at least one neighbor in F. Thus

    D\C ⊆ F ∪ ⋃_{f∈F} N_H(f) ∈ I.

This proves the lemma. In particular, if X is any positive set with [X]≤[A], then X∩A is positive. Applying the lemma to a copy C inside X∩A gives a copy D⊆B containing F with [D]≤[X]. The literal inclusion in B in this conclusion is useful in the next step. ∎

## 3. The descending-condition game

In round n, Empty plays p_n∈P, with p_n≤q_(n−1) when n>0, and Nonempty responds q_n≤p_n. Nonempty wins if there is one positive condition below every response. We apply the original paper's Proposition 83 game plan, using the lemma for all p and keeping track of actual copies.

Nonempty maintains nested actual induced copies B_0⊇B_1⊇⋯ and increasing finite sets F_n={x_0,…,x_n}⊆B_n, with all x_i distinct. At round 0 choose B_0 inside a representative of p_0. At a later round the preceding response was [A_(n−1)], where A_(n−1) was prepared by the lemma for B_(n−1), F_(n−1). As p_n≤[A_(n−1)], apply the lemma (with the final observation) to find B_n⊆B_(n−1) with F_(n−1)⊆B_n and [B_n]≤p_n.

Now choose a fresh x_n∈B_n. Use a fixed schedule listing each pair of disjoint finite subsets of ω infinitely often. If the scheduled pair consists of indices less than n and the vertices named by its first set induce no K_(p−1), require x_n to be adjacent to the first set's vertices and nonadjacent to the second set's vertices. This is an admissible one-point request in the copy B_n; otherwise pick any fresh vertex. Set F_n=F_(n−1)∪{x_n}, with F_(−1)=∅. Apply the lemma to B_n and F_n, obtaining A_n⊆B_n, and play q_n=[A_n]≤[B_n]≤p_n. All choices may be fixed in advance with a ground-model well-order, so this is a strategy.

In a resulting play, D=⋃_n F_n is a copy of H: every finite admissible request on D is eventually met by the schedule, and D is K_p-free as a subgraph of H. For each n, D is contained in B_(n+1). Its earlier vertices lie in F_n⊆B_(n+1), and its later vertices were chosen in the subsequent nested copies. Hence [D]≤[B_(n+1)]≤p_(n+1)≤q_n. Nonempty wins.

The regular-open completion of P is atomless: every positive set contains a copy of H, and by countable universality that copy contains two disjoint copies of H. The completion has a dense subset of size at most the continuum, namely P. The strategy transfers to the completion by choosing a P-condition below each Empty move and replaying it in P. Thus [Veličković, *Playful Boolean algebras*, Trans. Amer. Math. Soc. 296 (1986), 727–740](https://doi.org/10.2307/2000386) gives a dense σ-closed subset of its positive part. The exact version of the closure criterion is also stated as [Theorem 2.5 in Campero-Arena et al.](https://www.matmor.unam.mx/~oguzman/ForcingPropertiesQuotients.pdf#page=7). No large-cardinal hypothesis is used.

## 4. Why the actual quotient is not σ-closed

Embed the countable disjoint union of copies H^(i)≅H, i∈ω, with no edges between distinct copies, into H. Write X_i for their disjoint images and T_n=⋃_{i≥n}X_i. The classes [T_n] form a decreasing sequence of conditions in P. If a positive Y were below every T_n, then Y\T_0∈I and Y∩X_i∈I for every i, the latter because Y∩X_i⊆Y\T_(i+1). But Y∩T_0 is positive. Any copy of H in it must lie wholly within some X_i, since H is connected, contradicting Y∩X_i∈I. Connectivity follows from the one-point axiom: each nonadjacent pair has a common neighbor. This does not affect the dense σ-closed presentation.

Likewise the entire positive part of the complete regular-open algebra is not itself σ-closed: in any atomless complete Boolean algebra, the tail joins of a countable disjoint family of nonzero elements are positive and decrease to zero. Thus the parenthetical phrasing of the source's Theorem 84 should not be read literally as a closure claim about all nonzero elements of the completion.

## 5. Reusable form of the construction

For a countably infinite Fraïssé limit in a finite relational language with free amalgamation, the construction in Section 2 is the free amalgam of the base F⊔A₀ with one copy of A₀ for each embedding u:F→A₀. The attachment for u fixes F via u and fixes the base vertices Z_u with no Gaifman neighbor in u[F] outside the anchor; its other vertices are fresh. The induced restrictions coincide on F⊔Z_u, since there is no relation tuple connecting the two sides there. Every finite piece is obtained by finitely many permitted free amalgams. It therefore embeds over F in the limit, by the usual one-point extension property. If the limit is indivisible and each one-vertex Gaifman neighborhood contains no copy of the limit, D\C is again small. The exact same game proof (scheduling all one-point relation diagrams rather than graph neighbor sets) then gives a σ-closed forcing presentation. These separate hypotheses matter: in the Rado graph, for example, every one-vertex neighborhood contains a copy of the full graph, so the smallness step fails.

## 6. Classification for countably infinite homogeneous simple graphs

**Corollary.** Among all countably infinite ultrahomogeneous simple graphs, only the Rado graph has copy forcing that adds a real; every other one has copy forcing equivalent to a σ-closed forcing.

By the [Lachlan–Woodrow classification](https://scispace.com/pdf/countable-ultrahomogeneous-undirected-graphs-10bs8vdj34.pdf), up to complementation the list is the Rado graph, the finite-parameter Henson graphs, and disjoint unions of equal-sized complete graphs. Complementation does not change the family or inclusion order of induced copies. The Rado forcing adds a real by the Sacks factor of Guzmán–Todorcevic, and the Henson cases are covered above. For the graph consisting of m complete components of size n, with at least one of m,n countably infinite, there are three cases:

- If m is infinite and n is finite, a copy is exactly a union of infinitely many whole components: the separative quotient is the usual infinite subsets of ω modulo finite sets.
- If m is finite and n is infinite, a copy chooses an infinite subset in each of the m components. The separative quotient is the finite product of the same σ-closed forcing.
- If both are infinite, a set is positive exactly if infinitely many components meet it in infinitely many vertices. The nonpositive sets form the Fubini ideal Fin⊗Fin, so the same separative-order argument as in §1 gives the positive quotient modulo that ideal. For a decreasing sequence [U_i] there, each finite intersection ⋂_(i≤j) U_i remains positive. Choose a fresh component with infinite intersection at stage j and retain its entire infinite slice of that intersection. The union of the retained slices is positive. For each fixed i, its difference from U_i is supported on at most i components, so it is a lower bound in the quotient.

The component calculations are also cases of the earlier general analysis of disconnected binary structures in [Kurilić’s work](https://arxiv.org/abs/1303.2591). The corollary classifies real addition and σ-closed presentability, not forcing equivalence between distinct Henson parameters. ∎

## Source check

Published Problem 86 and Theorem 84: APAL 174 (2023), pp. 30–31. The newer Fund. Math. 272 article states that the p≥4 case was open as of that publication. Targeted searches for the exact problem, higher Henson copy forcing, and the resurrection construction located no later proof; absence of search results is not a claim of exhaustive priority. A read-only grep of the current repository matched an unrelated audit, not a manuscript for this problem.
