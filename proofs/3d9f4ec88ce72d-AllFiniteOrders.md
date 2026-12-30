# Point-finite convex families of every finite order: the exact weak choice principles

Source: Xing-Yu Hu, *Weak choice and diameter thresholds for minimal subcovers in real trees*, arXiv:2612.11815, Lemma 6, Proposition 12, the gate setup of Lemma 13, Proposition 15, Proposition 18, and pp. 32–33 of the PDF (the closed-ball construction). The paper states the point-finite diameter classification only for orders two through four. This proof removes that restriction, and gives a replacement for the locally finite gate-level argument. It is an extension of the published range, not a claim of priority or a separately numbered open question.

**Status:** complete paper proof of the finite-order extension; independent mathematical and source verification passed. External review and Lean formalization pending.

## Theorems (ZF)

A. For any finite integer m≥2, AC≤m implies that every family of nonempty geodesically convex subsets of a real tree with cover order at most m has an inclusion-minimal subfamily with the same union, without local finiteness. This implication is an equivalence by the lower-bound constructions in Hu (Propositions 12 and 15).

B. For any finite m≥2, AC≤m−1 implies the corresponding assertion for an all-open convex family whose union is connected. More generally the upper bound holds for a cover of the entire real tree by open convex sets. For m=2 it holds already in ZF (Hu, Proposition 18).

In particular, for fixed r>0 and D>2r, for covers of real trees of diameter at most D by balls of radius at least r and order at most m, the precise choice strength is AC≤m−1 in the all-open case and AC≤m in the all-closed or mixed case. These lower bounds already hold for complete trees and equal radii (Hu, Proposition 12 and the closed-ball construction on pp. 32–33). Thus the all-open/closed/mixed classification stated for m=2,3,4 extends to every finite m, with no local finiteness hypothesis.

## 1. Gates and finite groups, without completeness or local finiteness

Let T be a real tree, U a nonempty geodesically convex subset, and o a fixed root. Put a=inf{d(o,x):x∈U}. Pick x_0∈U and define g_U to be the point on [o,x_0] at distance a from o. For any x∈U the branch point p of o,x_0,x lies on [x_0,x]⊆U, hence d(o,p)≥a. Therefore g_U lies on [o,x] and is independent of x_0. Taking x within a+ε of the root shows that the corresponding branch point p∈U is within ε of g_U on [o,x_0]. Thus g_U∈closure_T(U), even if T is incomplete. For every x∈U the half-open segment (g_U,x] belongs to U: if x≠g_U and z lies strictly between them, choose y∈U sufficiently close to the gate so the branch point of g_U,x,y lies between g_U and z; convexity gives z∈[x,y]⊆U. If g_U∈U this also follows immediately from convexity.

For members with the same gate g partition them into (i) members containing g, and (ii) for each connected component C of T\{g}, members excluding g and contained in C. Each such member is in exactly one group, because otherwise its convexity would force it to contain g. A group of type (i) has size at most m by the order bound at g. For a finite collection of members of type (ii), choose one point from each (finite choice is provable in ZF). The initial segments from g to those points share a nonzero segment because the points lie in the same component of T\{g}; for finitely many segments, take the minimum of the positive pairwise overlap lengths with one fixed segment. That segment lies in every chosen member, so the group also has size at most m.

Under AC≤m, all those finite groups can simultaneously be given linear orders: apply the axiom repeatedly at most m times, deleting the chosen first element of each nonempty remaining group each time. No ordering of the set of groups is required.

## 2. Orientation and decomposition into finitely many forests

Let G be the intersection graph of the family. For U,V adjacent, choose x∈U∩V. Their gates both lie on [o,x], so they are comparable, and if they have equal depth they are equal. Orient an edge from the member with shallower gate to the one with deeper gate. At equal gate, orient edges from members containing the gate to members excluding it, and inside each group use its chosen linear order. Members of distinct gate-excluding components are disjoint and require no such comparison.

This orientation is acyclic: in a directed cycle gate depths could not decrease, so they would all equal; successive gates would then coincide, and the type (gate-containing before gate-excluding) could not decrease. All edges would thus fall in a single group oriented by a linear order, which has no directed cycle.

For every vertex U, its incoming neighbors together with U form a clique and in fact every finite subfamily of them has common intersection. If g_U∈U, an earlier adjacent member V either contains the same gate or has strictly shallower gate. In the latter case an intersection point x has g_U on (g_V,x], so V contains g_U. Hence all contain g_U. If g_U∉U, for each incoming V choose an intersection point x_V∈U∩V. All x_V lie in the same component of T\{g_U}, and V contains (g_U,x_V] since g_V lies on [o,g_U]; U contains this segment too. For any finite set of incoming neighbors these segments share a positive length initial segment as in §1. The bound on order implies at most m−1 incoming neighbors: m distinct incoming neighbors plus U would contradict the bound.

The incoming neighbors are pairwise adjacent. The acyclic orientation restricted to this finite clique gives a transitive tournament, hence a unique linear order without any extra choice. Let F_j for 1≤j≤m−1 consist of all edges u→v in which u is the j-th incoming neighbor of v. Each F_j has indegree at most one and no directed cycle. Its underlying undirected graph is a forest: an undirected simple finite cycle would contribute one incoming edge per vertex on average, and indegree at most one forces each to receive exactly one cycle edge. This forces a coherently directed cycle, a contradiction.

Under AC2 the components of each forest can be 2-colored simultaneously. Each nonempty connected tree graph has exactly two proper colorings with the fixed pair of colors (including the isolated-vertex case), by distance parity from any chosen vertex. Choosing one coloring for each component is precisely a choice from pairs. Do this for the disjointly indexed components of all finitely many F_j at once. Give each vertex the vector of its m−1 binary colors. Every edge belongs to some F_j and hence differs in that coordinate. We obtain a proper finite 2^(m−1)-coloring of G.

Since each color class is a disjoint family of sets, and bounded order implies point-finiteness, Hu's Lemma 6 supplies a minimal subfamily with the same union. This proves A. In particular the absence of well-founded gate levels is harmless; the finite forest decomposition replaces that part of the locally finite argument.

## 3. Saving one unit of choice for open covers

For a nonempty family of open convex sets with connected union, that union is itself an open convex subtree: the intersection graph is connected (otherwise the disjoint unions of components would give a separation), so its sets' union is geodesically convex by finite intersecting chains. Work in that real tree with the given family now a cover, and fix root o.

If an open U contains g_U, its gate must be o: any other gate would have points of U strictly closer to o along [o,g_U] by openness. The unique group of members containing o is a single finite set of size at most m; choose one linear order on it in ZF. For every gate-excluding group at g with component C, some member W of the cover contains g. It does not belong to the group, and its openness supplies a ball around g inside W. If this group contained m distinct members, choose one point in each. Their common positive initial segment from g would meet that ball, placing a point in those m members and in W, contradicting order m. So every such group has size at most m−1.

Under AC≤m−1 order all these bounded groups by repeated finite choices as in §1. When m≥3 this principle includes AC2, so the proof of §2 goes through unchanged. When m=2 use Hu's Proposition 18, which proves a least subfamily in ZF for the open order-two connected case. This proves B.

## 4. Necessity and exactness

Hu's Proposition 12 gives the lower bound AC≤m−1 from locally finite equal-radius open ball covers even on complete real trees of diameter at most (2+ε)r for any ε>0; hence the stronger nonlocally-finite assertion in B has precisely that strength.

For arbitrary convex families of order m, the same proposition gives AC2 when m≥3, and Proposition 15 supplies AC_k for each 3≤k≤m (the m=2 lower bound is also in the article's graph/convex-family construction or follows from the all-closed ball construction below). Thus the arbitrary convex-family statement in A implies AC≤m.

In the all-closed case, the construction on PDF pp. 32–33 starts from an arbitrary family of nonempty sets of size at most m, and attaches a unit segment at each specified trunk/stem point. The balls at the extra tips are required; the only remaining choice is exactly one W-ball per finite input block. No point belongs to more than m balls (the only possible m-fold overlaps are at the block markers; all other points meet at most two). This bound and the completeness/diameter estimate do not depend on m≤4; consequently taking the same construction for any finite m≥2 yields AC≤m from the all-closed minimal-subcover assertion. The mixed assertion includes that class, hence has at least the same strength. Our upper bound A applies to both.

The deductions give the full finite-order classification for D>2r. For D≤2r the original article already provides the relevant finite-order ZF result. No new Lean formalization is claimed.
