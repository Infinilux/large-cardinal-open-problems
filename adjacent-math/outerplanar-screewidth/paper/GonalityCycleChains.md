# Outerplanar gonality: a negative answer via alternating cycle lengths

**Status:** complete paper proof refuting the square-root upper bound in Rivera Laboy Question 5.2. Independent mathematical audit completed with no unresolved gap found; no external peer review or Lean verification claimed. The construction generalizes the equal-cycle-length chain technique of Hendrey.

Source question: Doel Rivera Laboy, *The scramble number of outerplanar graphs*, arXiv:2609.03755v2, Question 5.2, https://arxiv.org/pdf/2609.03755v2#page=13. Source technique: Kevin Hendrey, *Sparse graphs of high gonality*, arXiv:1606.06412v2, §4, especially Lemmas 8, 13–16, https://arxiv.org/pdf/1606.06412v2.

## 1. Construction and result

Take a finite list of integers b_1,...,b_s≥3. Write L=lcm(b_1,...,b_s). For a positive integer r form a chain G of rs simple cycles, with lengths b_1,...,b_s repeated r times. Precisely, cycle B_i has adjacent distinguished vertices v_{i−1},v_i, for 1≤i≤rs. Consecutive cycles intersect only at their indicated shared vertex, and nonconsecutive cycles are disjoint. The ends v_0 and v_{rs} belong to the first and last cycles only. This is a connected simple outerplanar graph: each new cycle can be drawn at the preceding cut vertex in the outer face, keeping all vertices on the outer face.

We prove

    gon(G) ≥ min(L, ceil((r+1)/3)).

In particular take k≥3, the list (k,k+1), r=k². Then L=k(k+1), n=1+k²(2k−1), and gon(G)≥ceil((k²+1)/3)=Ω(n^(2/3)). This disproves the universal O(√n) conjecture for simple outerplanar graphs.

We also give a near-linear lower bound up to a logarithmic factor squared in §5.

## 2. Reduced divisors and progressing down the chain

We use the standard graph divisor definitions. For an effective divisor D and vertex v, D is v-reduced if no nonempty subset of vertices avoiding v can be legally fired from D. For an effective divisor class in a connected graph the v-reduced effective representative exists and is unique (Hendrey, Lemma 8). It maximizes the number of chips at v among equivalent effective divisors (Hendrey, Lemma 14).

For clarity, the maximizing property follows directly: if an effective E equivalent to a v-reduced D has E(v)>D(v), write E=D−Δh for an integer-valued firing function h with graph Laplacian Δ. Then v cannot be a vertex maximizing h, since at such a vertex Δh(v)≥0. Let S be the nonempty set of maxima of h, avoiding v. For x∈S, E(x)≥0 implies D(x)≥Δh(x)≥|E_G(x,V\S)|, so S is a legal firing set, contradiction.

Let D be the v_0-reduced effective representative of a positive-rank divisor of degree d. For i=1,...,rs put

    t_i = ∑_{w∈V(B_i)\{v_{i−1}}} D(w).

These vertex sets partition V(G)\{v_0}: each common cut vertex is counted in the preceding block and no other block. Thus ∑t_i=d−D(v_0)≤d.

Let D_i be the v_i-reduced equivalent effective divisor and f_i=D_i(v_i). Positive rank means that an equivalent effective divisor can put a chip at any given vertex, so

    1 ≤ f_i ≤ d   (0≤i≤rs).

We claim D_i can be obtained from D_{i−1} by changing only the divisor on B_i, and that all vertices strictly on the right of v_i are unchanged from D. This can be proved inductively without any assumption on the number t_i.

Consider B_i and the two subgraphs attached at its entry and exit (possibly empty except for their attachment vertex). Each attachment subgraph has no edge to the cycle or to the other attachment except through its own attachment vertex. Before reducing to the next root, both attached subgraphs are reduced at their attachment vertices: the left one is reduced because D_{i−1} is globally v_{i−1}-reduced; the right one is reduced because any legal firing subset in it avoiding v_i would also be a legal firing subset of G avoiding v_{i−1}. Reducedness in each attached subgraph is independent of the chips at its root, since the root is excluded from any tested firing set.

Reduce the restriction D_{i−1}|B_i within the cycle to a v_i-reduced effective divisor. Extend the resulting integer firing function to the left and right subgraphs as a constant equal to its value at the corresponding attachment vertex. This changes the divisor only on B_i, preserving effectivity everywhere and the divisor class. Both attached subgraphs remain reduced at their own roots because no off-root chip count changed.

The resulting global divisor is v_i-reduced: suppose a nonempty legal firing subset S avoided v_i. If it meets B_i, S∩B_i gives a nonempty legal firing subset of the cycle avoiding v_i (each fired cycle vertex has no more outgoing cycle edges than outgoing global edges), contradicting the cycle reduction. If it does not meet B_i, its nonempty intersection with one attached subgraph avoids that attachment root and is a legal firing subset there, again impossible. Uniqueness proves that the resulting divisor is D_i. This proves the claimed progression and tail preservation by induction.

In particular the degree of D_{i−1}|B_i is exactly f_{i−1}+t_i, since the chips on B_i off its entry had not changed before the i-th reduction. Therefore

    f_i ≤ f_{i−1}+t_i.                                    (1)

## 3. A clean cycle forces a loss unless a divisibility holds

If t_i=0, the restriction D_{i−1}|B_i is f_{i−1} chips at the entry. In particular f_i≤f_{i−1}. Moreover equality would mean the reduced effective divisor within that cycle has every one of those chips at the adjacent exit.

For a cycle of length b label its vertices consecutively by residues in Z/bZ, with entry label 0 and exit label 1. The weighted residue ∑_x label(x)D(x) mod b is preserved by chip-firing: firing a vertex changes the weighted sum by the sum of its two neighbor labels minus twice its own label, which is zero modulo b. Integer firing functions are integer linear combinations of vertex firings. Thus moving all f chips from label 0 to label 1 is possible only if b divides f. This is the needed direction of Hendrey Lemma 15. We conclude that

    t_i=0 and b_i∤f_{i−1}  ⇒  f_i≤f_{i−1}−1.              (2)

We do not need the converse, nor any stronger characterization of cycle equivalence.

## 4. Count clean repetitions

Assume d<L. Call one of the r repetitions of the list *clean* if t_i=0 for every cycle in that repetition. For a clean repetition, (1) says the f_i never increase. If there were no strict decrease, the common positive value f would be divisible by every b_j by (2), hence by L. But f≤d<L, contradiction. Every clean repetition therefore loses at least one unit.

An unclean repetition can increase f by at most the sum of its t_i's, by (1). At most ∑t_i≤d repetitions are unclean, so at least r−d are clean (the inequality is harmless if the right-hand side is negative). Summing the changes over all repetitions gives

    f_{rs} ≤ f_0 + ∑t_i − (# clean)
             ≤ d + d − (r−d) = 3d−r.

Since f_{rs}≥1 by positive rank, we have d≥(r+1)/3. If instead d≥L, the alternative bound applies. Taking the minimum over all positive-rank divisors proves

    gon(G) ≥ min(L, ceil((r+1)/3)),

as asserted.

For (b_1,b_2)=(k,k+1), the LCM equals k(k+1), and with r=k² the claimed Ω(n^(2/3)) family follows. This is incompatible with any constant times √n.

## 5. A larger asymptotic obstruction

One can use the list 3,4,...,m for even m≥4, and take r=L=lcm(3,...,m). Then L=lcm(1,...,m) and

    n−1 = L · (m(m−1)/2−1),      gon(G) ≥ (L+1)/3.

Writing m=2a, the integer binomial(m,a) divides L: for each prime p, its p-adic valuation is the sum of the floor differences floor(m/p^j)−2floor(a/p^j), each zero or one, hence at most floor(log_p m), the exponent of p in L. Also binomial(m,a)≥2^m/(m+1), by maximality of the central binomial coefficient and the binomial theorem. Hence log_2(n)≥log_2 L≥m−log_2(m+1)≥m/2 for even m≥6 (the finitely many small cases are irrelevant). Consequently

    n−1 ≤ 2L (log_2 n)^2,
    gon(G) ≥ (n−1)/(6(log_2 n)^2).

Thus there is an infinite family of connected simple outerplanar graphs with gonality Ω(n/log² n). No external number-theoretic estimates are required.

## 6. Relationship to the companion question

The construction remains outerplanar, so the star-separator proof of Q5.1 in this repository gives an O(√n) bound on its screewidth. There is therefore a strong asymptotic separation between the screewidth and divisorial gonality on simple outerplanar graphs: along the family above, screewidth is O(√n) while gonality is Ω(n/log² n).

中文：将长度互素的两类简单环交替串联，每个环的进入点和离开点相邻。若某段没有预置筹码，想把全部筹码从进入点搬到离开点，就必须满足环长整除筹码数。两类环长的最小公倍数很大；若总筹码数比它小，每个无预置筹码的完整重复段至少损失一枚可传递筹码。将损失与至多 d 个含预置筹码的重复段相比较，得到至少 r/3 枚筹码的下界。取交替长度 k、k+1 和 k² 段，给出 Ω(n^(2/3)) 反例；用 3 至 m 的所有环长重复可进一步得到 Ω(n/log² n) 的连通简单外平面图族，否定 O(√n) 猜想。
