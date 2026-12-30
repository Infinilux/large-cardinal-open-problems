# Sidestepping domination and exact graph optimization

**Candidate complete answers to Questions 3 and 4** of Édouard Bonnet, *Answering Related Questions*, [arXiv:2501.10633v2, §1.3](https://arxiv.org/html/2501.10633v2#S1.SS3), and [ESA 2026, article 73](https://doi.org/10.4230/LIPIcs.ESA.2026.73). These answers determine the exponents in the same sense as the paper's table, not the exact threshold constants. Paper proof, external review pending.

## Q3: Dominating Set with maximum-degree edit distance

For each fixed 0<ε<1, Sidestep(Dominating Set, distΔ, floor(N^(1−ε))) is NP-hard. For every fixed positive integer s, radius floor(N/s) is polynomially tractable as observed in the paper. Consequently the hardness radius exponent is 1.

Use the NP-hard fixed-factor gap γ(G)≤k versus γ(G)>rk for any fixed integer r (the set-cover gap hardness of [Dinur–Steurer 2014](https://www.dsteurer.org/paper/productgames.pdf)). In the standard split graph reduction, make the set vertices a clique and the element vertices independent with incidence edges. Every set cover dominates; any dominating set can replace each element vertex by an incident set vertex without increasing its size or losing its covered elements, and the resulting set vertices cover all elements. Empty/uncovered/trivial instances can be treated directly. Thus the optimum domination number is the set-cover optimum.

Fix r>2/ε, and an integer M large enough that h=ε(M+1)−1>1 and rh>M+1. Replace every vertex of the input n-vertex graph G by a clique of t=n^M twins and each original edge by a complete bipartite connection between the bags. The new graph G' has N=nt vertices; threshold is rk (if rk>N, handle separately). Write d=floor(N^(1−ε)), so d/t≤n^(−h). Let H be **any** graph on that vertex set with Δ(E(H)△E(G'))≤d.

* Yes case. For each vertex of a dominating set of G of size at most k, sample r independent uniform representatives from its bag with replacement. Every target vertex has some such bag in its closed neighborhood in G'; at most d of its t candidates cease to dominate it in H (the vertex itself still dominates itself). The chance the target is missed is at most (d/t)^r. The union bound N(d/t)^r≤n^(M+1−rh)<1 gives a set of at most rk representatives dominating H. If the decision convention requires exactly rk vertices, extend that set arbitrarily.
* No case. Suppose H has a dominating set of at most rk vertices. Its bag projection misses the closed neighborhood of some original vertex, by the original gap. No selected vertex was originally adjacent to any vertex in that missed bag, nor lies there. Each can gain at most d neighbors there; together they can cover at most rk d ≤ rn t n^(−h)<t for all sufficiently large n. Contradiction.

The reduction is deterministic: random sampling is used only as an existence proof valid for every admissible H. The finitely many small input sizes can be decided by brute force. The input-size exponent is fixed once ε is fixed, hence polynomial.

Upper side: for threshold k≤s brute force on G suffices; for k>s choose k vertices and distribute the other N−k among them into groups of size at most ceil((N−k)/k)≤floor(N/s). Add only the star edges needed for these assigned vertices. The edit graph has the required max degree (for nontrivial N≥s). Thus the known upper side and this robust lower side match at exponent 1.

## Q4: Exact optimization for the five problems

The sharp exponent is 1/2 for distΔ and 4/3 for dist_e for maximum independent set, maximum clique, minimum vertex cover, minimum coloring and minimum clique cover.

For any k∈[1,N], partition the N original vertices into k balanced nonempty groups, with sizes q or q+1, where N=qk+r, 0≤r<k. Mark one representative per group. Complete all groups to cliques, and remove all edges among the representatives. The changes are disjoint kinds, and preserve the complete groups. The modified graph has an independent set of size k (the representatives), and no larger independent set because every group is a clique. A minimum vertex cover is its complement. Complementing both input and output gives the analogous exact maximum clique construction. Conversely, make the k groups independent and join all representatives pairwise; this is the complement transformation. The resulting graph has a valid k-coloring and a k-clique, proving that coloring optimality is exact. Complement again gives minimum clique cover.

The maximum-degree edit distance is at most k+ceil(N/k)−2, and the edge-edit distance at most
binom(k,2)+(k−r)binom(q,2)+r binom(q+1,2).
Choose k=ceil(sqrt(N)) for degree, and k=min(N,ceil(N^(2/3))) for edge edits. The resulting bounds are respectively 2ceil(sqrt(N))−2 and (1+o(1))N^(4/3). All exact optimal witnesses are explicitly output in polynomial time. No claim of sharp leading coefficients is needed.

For the matching NP-hardness exponents, the paper's Theorem 5 gives the corresponding decision lower bounds N^(1/2−ε) and N^(4/3−ε) for any fixed ε>0. An exact-optimization sidestep solver on the graph alone would produce an admissibly close graph with its exact optimum; comparing that optimum to the original threshold gives the answer to the decision sidestep on that very graph, retaining the threshold. For variants requiring witnesses, truncate an independent set/clique, extend a vertex cover, or split color/cover classes when needed. Thus each optimization task inherits the matching decision hardness exponent.

## Scope and source audit

The 2026 formal ESA version still explicitly lists Q3 and Q4. Q3 solves the polynomial-order radius in the paper's convention; Q4 solves both metrics for all five listed optimization analogues together. Do not claim exact constants or a solution to unrelated Q1, Q2, Q5 or Q6. Source and prior-answer checks: original current arXiv and ESA version, author publication page, live WRS research/answers indexes (source id and title, Sidestep, hardness radius: only Q2 edge-edit answer), IIS indexes, targeted TR, aiXiv, Hexagon, Luminary, Transoperability and public web searches. No matching prior Q3/Q4 answer was found in this bounded check. The known gap theorem, decision lower bounds, and Q3 upper bound are credited, not claimed as new.
