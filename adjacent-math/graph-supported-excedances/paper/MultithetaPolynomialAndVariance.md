# Multitheta graphs: polynomial count and extremal variance

Source: Yaqubi–Mirzavaziri, [Excedances of graph-supported permutations and the order of the vertices](https://arxiv.org/pdf/2612.39302#page=12), Questions 8.4 and 8.5. We solve both classification questions on one explicit graph family, but do not classify arbitrary graphs.

Let G be a simple multitheta: r≥3 internally disjoint paths P_i between two terminals u,v, of lengths l_i≥1, with at most one length-one path. Orient each path notionally from u to v. Each order induces a count a_i of ascending edges along it and circulation s_i=2a_i−l_i. The cycle made of P_i and P_j has circulation s_i−s_j when directed along P_i then back along P_j. Every simple cycle of G has this form, and they all meet the terminals.

## Exact equality with the upper bound N(G)

**Theorem.** The number of distinct unweighted excedance polynomials equals the source's N(G) iff all l_i are distinct, or the graph is the diamond with lengths (1,2,2). The r=2 cycle case is already covered by the source.

Let M_d(A,B) denote the matching polynomial of the path on d vertices, with a monomer contributing A and a dimer B. Then M₀=1,M₁=A,M_d=A M_{d−1}+B M_{d−2}. In the unweighted permutation polynomial, permutations consisting exclusively of fixed points and transpositions give an order-independent contribution. Every other supported permutation contains exactly one directed cycle of length ≥3, since all such cycles share u,v. Its remaining vertices lie in disjoint internal-vertex paths of the unused arms, with just fixed points or transpositions. Put A=xy, B=xt in the variables of the source. The order-dependent part of the polynomial is exactly
\[
 \sum_{i<j} x(t^{k_{ij}}+t^{l_i+l_j-k_{ij}})
                   \prod_{h\ne i,j}M_{l_h-1}(A,B),                 \tag{1}
\]
where k_{ij}=a_i+(l_j-a_j) is the number of ascending arcs for one cycle direction.

The total ring polynomial separates the contributions for each cycle length L=l_i+l_j: if a monomial x^p y^q occurs in the part containing a long cycle and j exterior transpositions, then p=1+j+q and L=|V(G)|−q−2j. Thus j and L are determined from p,q. The order-independent purely matching part can first be subtracted.

Suppose all path lengths are distinct. For any fixed L, the rational functions
\[
 \frac{1}{M_{l_i-1}(A,B)M_{l_j-1}(A,B)}\quad(l_i+l_j=L)
\]
are linearly independent over Q(t). Indeed, specialize A=z+1,B=−z. The recurrence gives M_{l-1}=(z^l−1)/(z−1). In a nontrivial linear combination choose the largest path length l among nonzero coefficients. It occurs in exactly one such pair because its partner must have length L−l and all lengths are distinct. At a primitive l-th root of unity, that summand has a pole and no other summand does, since every other participating length is <l. The numerator (z−1)² does not cancel the pole as l≥2 for this largest length. This contradicts a zero relation, proving independence. Multiplying (1) by the inverse of the full product of path matching polynomials and comparing for fixed L therefore recovers every coefficient t^{k_{ij}}+t^{L−k_{ij}}. Here A,B are algebraically independent over Q(t) by their definitions in x,y. Hence the unweighted polynomial determines all absolute circulations. By the source's Lemma 6.2 and Theorem 6.3, orders with the same polynomial are similar, and therefore the number attains N(G).

Conversely suppose two arms have equal length l≥2. Choose ascent counts 0 and 1 for these two arms, and zero for the other arms. This is an acyclic orientation: the only possible directed cycle would require one fully ascending and another fully descending arm, but no arm is fully ascending. It has a linear extension to a total order. Swapping the two equal-length arms is a graph automorphism, so the resulting polynomial is the same. To see when the orientations could be similar, their nonzero circulation on the cycle between the swapped arms changes sign. All circulations would have to reverse (rather than remain unchanged), because the graph is 2-connected. Comparing a cycle with any other arm h would require s_h equal to the mean of the two interchanged s-values, which is −l+1. With all other ascent counts zero this requires l_h=l−1 for every h. If any such arm has l_h≥2, change its ascent count to one before swapping; this still permits an acyclic orientation and breaks the required equality. The only remaining case is l=2 and all other lengths one; simplicity forces exactly one other arm, giving the diamond.

For the diamond its chromatic polynomial is q(q−1)(q−2)^2, so its Tutte value at (1,0) is 4 and N(G)=2 as a single block. It is not a block graph with complete blocks, so the source's order-dependence criterion (Theorem 4.3 for variance) ensures at least two distinct polynomials. The universal upper bound gives equality. Every other repeated-length multitheta has two nonsimilar orders with the same polynomial by the construction above, proving strict inequality. This establishes the claimed classification.

## Exact extremal variance orders on multitheta graphs

Fix the paper's positive weighting parameters x₀,y₀. Let m_i=M_{l_i-1}(x₀y₀,x₀)>0, and let Z be the total normalization of the graph-supported permutation weights at t=1. Removing the order-independent variance term in Theorem 5.1, the circulation quadratic to optimize is
\[
 Q=\sum_{i<j}w_{ij}(s_i-s_j)^2,\qquad
 w_{ij}=\frac{2x_0}{Z}\prod_{h\ne i,j}m_h=\frac{C}{m_i m_j},
\]
where C=2x₀∏_h m_h/Z>0. This follows from the two possible orientations of each long cycle and the exterior matching polynomials. As above the feasible integers s_i range from −l_i to l_i in steps of two, with the sole restriction that some arm cannot be fully ascending while another is fully descending; this is exactly the acyclicity restriction and any acyclic orientation has a total-order extension.

**Minimum.** The pairwise lower bound is zero when l_i,l_j have the same parity and one otherwise. All bounds are simultaneously attained by s_i=0 for even l_i and s_i=1 for odd l_i, giving an acyclic orientation since none is fully descending. Since all coefficients are positive, all minimizing orders are exactly those feasible s-vectors for which each same-parity pair is equal and each opposite-parity pair differs in absolute value by one. This characterizes the minimum even when there is only one parity present.

**Maximum.** Global reversal changes all s signs without changing Q. Every acyclic orientation can be reversed if necessary so that no arm is fully descending; then s_i independently ranges over integers −l_i+2,…,l_i in steps of two. For every arm with l_i≥2 the quadratic is strictly convex in its coordinate (sum of incident positive weights), so a maximum cannot use an interior value. For l_i=1 there is only one allowed value. Thus maxima, up to global reversal, have s_i=1+η_i(l_i−1), η_i∈{±1}. Expanding Q gives
\[
 Q=C\left[
 \left(\sum_i m_i^{-1}\right)\sum_i (l_i-1)^2/m_i
 -\left(\sum_i\eta_i(l_i-1)/m_i\right)^2
 \right].
\]
The first term is independent of signs, so the maximizing orders are exactly the choices of signs minimizing the absolute signed sum \(|\sum_i\eta_i(l_i-1)/m_i|\), followed by any linear extension of the corresponding orientation and optionally global reversal. This is a precise reduction to the most balanced bipartition of explicit positive arm weights (zero weights irrelevant). Conversely any such optimal sign assignment yields an acyclic orientation in the no-descents domain and hence a maximizing order. This resolves both extremal order descriptions within this family for arbitrary positive x₀,y₀.

Status: exact complete subclass results for the two questions; no arbitrary-graph classification claimed.
