# The almost-refinement order of the random algebra is Tukey equivalent to the null ideal

**Status:** Complete ZFC candidate paper proof; no Lean or independent external review.

[Brendle–Hrušák–Parente, *Almost refinement, reaping, and ultrafilter numbers*, arXiv:2410.18595v2, Question 3.16, p. 7–8](https://arxiv.org/pdf/2410.18595v2#page=8) ask whether the dominating number of the almost-refinement order of the random algebra equals cof(N), the cofinality of the Lebesgue null ideal. We prove the stronger statement of Tukey equivalence:
$$
\mathrm{Part}^*(\mathbb B_\omega)\equiv_T
(\mathcal N,\subseteq,\mathcal N).
$$
In particular
$$
\mathfrak d(\mathrm{Part}^*(\mathbb B_\omega))=\operatorname{cof}(\mathcal N),
\qquad
\mathfrak b(\mathrm{Part}^*(\mathbb B_\omega))=\operatorname{add}(\mathcal N).
$$
This determines the entire Galois–Tukey type, not just the number requested.

## 1. Background

Use fair-coin probability mu on X=2^omega; B is the algebra of Borel subsets modulo mu-null sets. Write Part(B) for its countable maximal antichains. For A,B' in Part(B), A≤B' means B' refines A modulo null sets; A≤*B' means B' refines the antichain obtained by merging finitely many cells of A into one. These are precisely the original authors' Definitions 3.1–3.2. They prove (Theorem 3.8, and the discussion directly before Q3.16 using Fremlin's theorem) that N≤_T Part*(B). We give the reverse connection.

Fix h(n)=n+1. Let Lc(omega,h) be the relational system of functions in omega^omega and slaloms sigma with sigma(n) a subset of omega of size ≤h(n), under eventual coordinatewise membership. Bartoszyński's localization theorem gives
$$
\mathrm{Lc}(\omega,h)\equiv_T(\mathcal N,\subseteq,\mathcal N).
$$
For the explicitly relational-system formulation see [D. Mejía, *Forcing techniques for Cichoń's Maximum*, arXiv:2402.11852, Theorem 2.4](https://arxiv.org/pdf/2402.11852), which gives the Tukey equivalence for every h tending to infinity. We use the ordinary (non-effective) forms of these two established theorems.

A partition A in Part(B) can be represented by a Borel labeling F_A:X→omega whose non-null fibers are exactly the cells of A: take countably many disjoint Borel representatives and assign the null remainder arbitrarily. Let (q_j:j<omega) enumerate the countable set of all finite-valued locally constant maps X→omega. These maps are dense in agreement in measure among Borel maps X→omega, since one first retains finitely many fibers covering almost all measure, approximates those by clopens, and disjointifies finitely many approximations. Fix epsilon_n=2^{-n-4}. Choose for each partition A a code a_A∈omega^omega such that
$$
\mu\{x:q_{a_A(n)}(x)\ne F_A(x)\}<\epsilon_n
$$
for all n. Thus q_{a_A(n)}→F_A by eventual pointwise agreement almost everywhere (Borel–Cantelli), and adjacent approximants differ on measure <2epsilon_n.

## 2. A single exact-refining partition for a localized tail

Fix a slalom sigma. At level n call a pair (j,l)∈sigma(n)×sigma(n+1) an admissible edge if mu({x:q_j(x)≠q_l(x)})≤2epsilon_n. Define
$$
E_n=\bigcup\{\{x:q_j(x)\ne q_l(x)\}:(j,l)\text{ admissible at level }n\}.
$$
The number of edges is at most (n+1)(n+2). Hence
$$
\sum_n\mu(E_n)\le\sum_n (n+1)(n+2)2\epsilon_n<\infty.
$$
There is a conull set of x outside all late E_n, by Borel–Cantelli. This is a *uniform* exceptional set, independent of a localized path through the slalom.

Fix k<omega. Partition that conull set by the least n≥k such that x∉E_m for all m≥n. Denote the resulting Borel pieces D_{k,n}, n≥k. For each such n subdivide D_{k,n} by the finite tuple of values
$$
(q_j(x):j\in\sigma(n)).
$$
The tuple has finitely many possible values since every q_j has finite range (if sigma(n) is empty the tuple is empty). Discard null cells. The resulting countable Borel partition modulo null gives a maximal antichain B_{sigma,k}.

**Claim.** If a_A(n)∈sigma(n) for all n≥k then A≤B_{sigma,k} (exact refinement).

Indeed the path of approximants of A has admissible successive edges for all n≥k. If x∈D_{k,n}, every admissible edge beyond stage n has matching values at x. Consequently for that path q_{a_A(m)}(x)=q_{a_A(n)}(x) for all m≥n. Outside the null exceptional set where the individual path fails to agree eventually with F_A, F_A(x)=q_{a_A(n)}(x). On a fixed cell of B_{sigma,k} the latter value is constant by construction. Thus that cell is contained modulo null in a fiber of F_A. This proves the claim for all localized paths; the exceptional null set for convergence of each individual path may depend on A, as is appropriate for inclusion in the measure algebra. We did not require a single null set for uncountably many different path limits.

## 3. Folding countably many exact refinements into one almost refinement

We give the elementary countable-directedness fact for the random algebra explicitly. Given countably many partitions P_i, fix Borel labels F_i as above. For each m choose a Borel set U_m of measure >1-2^{-m-2} on which all F_i for i≤m have bounded (finite) ranges. This is possible by continuity of probability and a union bound for finitely many labels. Define H_n=intersection_{m≥n}U_m. These are increasing Borel sets and have conull union. On H_n every F_i, including i>n, has bounded range: use any m≥max(n,i). Partition H_n minus the preceding H_{n-1} (with H_{-1}=empty) by the finite tuple (F_i:i≤n), discarding null cells. The resulting countable partition P is maximal.

For any fixed i, all pieces in stages n≥i refine P_i. In the finitely many earlier stages, their combined set lies in H_i where F_i has bounded range; these pieces meet only finitely many cells of P_i. Merge those finitely many cells. The resulting partition is exactly refined by P, proving P_i≤*P. Thus every countable family has a common almost refinement.

For each sigma choose one common almost refinement B_sigma of the family (B_{sigma,k}:k<omega) from Section 2. If a_A∈*sigma then choose k witnessing eventual membership. Section 2 gives A≤B_{sigma,k} and we have B_{sigma,k}≤*B_sigma. These imply A≤*B_sigma: the finitely many B_{sigma,k}-cells merged in witnessing the second relation lie under finitely many A-cells by the first; merge all those A-cells. Every resulting cell of B_sigma is below one of these merged or unchanged A-cells.

Hence
$$
a_A\in^*\sigma\quad\Longrightarrow\quad A\le^* B_\sigma.
$$
The maps A↦a_A and sigma↦B_sigma give exactly the Galois–Tukey connection Part*(B)≤_T Lc(omega,h) required, with no dependence of the right output on the individual partition A or on its localization cutoff k.

Composing with Bartoszyński's equivalence and the reverse inequality already proved by Brendle–Hrušák–Parente gives the stated full Tukey equivalence. Since the dominating and bounding numbers of the inclusion order of the null ideal are cof(N) and add(N), the two displayed equalities follow. Their Corollary 3.9 likewise gives d(Part(B))=cof(N), since exact and almost refinement have the same dominating number for ccc Boolean algebras; indeed the B_{sigma,k} from Section 2 directly witness this exact-refinement cofinality.

The upper bound applies in the same way to the partition order of any separable probability measure algebra, using a countable dense Boolean subalgebra in place of clopens. Here the lower bound is the one from the original paper for the (nonatomic separable) random algebra.

## 4. Scope and priority

The essential new step is the summable union of disagreement sets over all **admissible** edges of a slalom, rather than all pairs of its approximants (which need not be close). Every eventually localized approximation path then stabilizes uniformly outside that union, allowing one countable partition to refine all paths with a specified tail cutoff. Folding the countably many cutoffs via the random algebra's weak distributivity proves the actual Tukey connection rather than only a cardinal inequality.

Public searches by exact question number, paper title, random-algebra almost refinement, and Hexagon/WRS/aiXiv indexing found no matching answer; no exhaustive priority or external referee verification is claimed. The result uses ordinary ZFC plus the cited established localization theorem and the source's lower Tukey bound. No large-cardinal hypotheses or Lean.


## 5. Consequence: the reaping number of the reduced random algebra

Combining the preceding theorem with the original paper also computes the reaping number of the reduced power:
$$
\mathfrak r(\mathbb B_\omega^\omega/\mathrm{Fin})
=\max\{\mathfrak r,\operatorname{cof}(\mathcal N)\}.
$$
Indeed Theorem 4.4 of Brendle–Hrušák–Parente yields R(B^omega/Fin)≤_T Part*(B);R(P(omega)/fin), using their sequential composition. The dominating number of the latter is the product of the two dominating numbers (Proposition 2.6). Our Q3.16 solution gives the upper bound. Proposition 4.3 gives the lower bound by classical r. For the other lower bound, any reaping family of representative sequences in the reduced algebra gives a reaping family in B of no greater infinite cardinality by taking all nonzero coordinate values: a constant sequence with value b is decided modulo Fin by some nonzero sequence of the family, so a nonzero sufficiently late coordinate lies below b or its complement. Burke's [Weakly dense subsets of the measure algebra (1989)](https://doi.org/10.1090/S0002-9939-1989-0961402-3) identifies r(B) with the Boolean order-density of the homogeneous measure algebra, and [Cichoń and Pawlikowski, *On dense subsets of the measure algebra* (1985)](https://doi.org/10.1090/S0002-9939-1985-0781072-3) identify its density with cof(N). Hence the second lower bound. In addition the same sequential-composition theorem gives
$$
\min\{\mathfrak s,\operatorname{add}(\mathcal N)\}
\leq\mathfrak s(\mathbb B_\omega^\omega/\mathrm{Fin})\leq\mathfrak s.
$$
The first inequality uses our full Tukey classification and Proposition 2.6, the second uses Proposition 4.3. We do not assert equality for the splitting number here. These are consequences of the same Q3.16 result, not additional independently posed questions counted as solved.


## 6. Exact splitting number: a density-oscillation reduction

The remaining bound in Section 5 can also be sharpened. We prove, in ZFC,
$$
(\mathcal N,\subseteq,\mathcal N)\le_T
R(\mathbb B_\omega^\omega/\mathrm{Fin}).
$$
Together with the original sequential-composition upper bound and the classical reaping reduction, this gives the exact companion formula
$$
\boxed{\mathfrak s(\mathbb B_\omega^\omega/\mathrm{Fin})
=\min\{\mathfrak s,\operatorname{add}(\mathcal N)\}.}
$$
The construction below is independent of the cardinal weak-density equality used in Section 5; it gives explicit relational maps, including the corresponding lower bound on the reaping number.

Use the Cantor probability space X=2^omega throughout. Write G for the countable group of finite-support bit flips acting on X. For a positive measure-algebra element r define its canonical set of density-one points
$$
P_r=\{x:\lim_{k\to\infty}\mu(r\cap[x\upharpoonright k])/\mu([x\upharpoonright k])=1\}.
$$
It is Borel and independent of the chosen representative of r, since every displayed cylinder measure is independent of that representative. The dyadic density theorem (equivalently martingale convergence for the increasing finite cylinder algebras) gives mu(P_r)=mu(r)>0. Consequently G P_r is conull: this Borel set is invariant under all finite changes, hence is a tail event, so Kolmogorov's zero-one law applies. Define the Borel null set
$$
D(r)=X\setminus G P_r.
$$

**Density-oscillation lemma.** For every null set H⊆X there is a Borel set c such that at each x∈H the cylinder density of c has liminf zero and limsup one.

Proof. Start with U_0=X. Inductively decompose the open set U_n into disjoint basic cylinders of length at least n (take the minimal strings of length at least n whose cylinder is contained in U_n). In every such cylinder C choose an open subset V_C of C containing H∩C and of measure less than 2^(-n-2) mu(C), using outer regularity and nullity. Set U_(n+1)=union_C V_C. Thus H⊆U_(n+1)⊆U_n. Let c be the union of U_n\U_(n+1) for even n. At x∈H its level-n cylinder C_n in the above decomposition has length at least n. On C_n the entire shell C_n\U_(n+1) has the color determined by the parity of n, and that shell occupies more than 1-2^(-n-2) of C_n. Taking even and odd n proves the two limits. All sets in the construction except H itself are Borel, and there is no assumption that H is closed or non-dense. QED.

For each N∈N take H=GN, which is null because G is countable and measure-preserving. Choose c_N from the lemma for this H. If [c_N] R r in the random algebra, with r positive, then either r≤[c_N] or r≤[X\c_N]. In the first case every x∈P_r has cylinder density one for c_N, and in the second case every such x has cylinder density zero for c_N. Both are impossible at any point of H by the lemma. Thus P_r∩GN=empty. Since G is a group, this is equivalent to G P_r∩N=empty, i.e.
$$
[c_N] R r\quad\Longrightarrow\quad N\subseteq D(r).
$$
This already gives a uniform reduction of the null ideal to the single-algebra reaping relation; it is a direct density-point argument rather than an appeal to equality of cardinal invariants.

For the reduced power, send N to the constant sequence with value [c_N]. For each positive reduced-power element [f]_Fin fix one representative f and set
$$
D_f=\bigcup_{n:f(n)>0}D(f(n)).
$$
It is a Borel null set. If the constant sequence is reaped by [f]_Fin, then for sufficiently late coordinates either f(n)≤[c_N] holds throughout, or f(n)≤[X\c_N] holds throughout. The support of f is infinite, so choose a positive coordinate past that cutoff. The displayed implication gives N⊆D(f(n))⊆D_f. These are precisely the two required Tukey maps; choosing one representative for each class causes no issue since the reaping implication concerns all sufficiently late coordinates.

By monotonicity of bounding and dominating numbers, this proves s(B^omega/Fin)≤add(N) and r(B^omega/Fin)≥cof(N). The other upper bound s(B^omega/Fin)≤s and the lower bound r(B^omega/Fin)≥r follow from Proposition 4.3 of the source. Theorem 4.4 and Proposition 2.6, together with our exact Part*(B) Tukey type, give the opposite inequalities. Both cardinal invariants of the reduced random algebra are therefore determined exactly, in parallel to the source's Corollary 4.10 for the Cohen algebra.

This supplements the answer to Q3.16 rather than claiming another independently posed open question. Limited public exact-keyword searches for reduced random algebra splitting/weak density did not locate this explicit formula or the relational reduction. Burke's earlier theorem on weak density remains credited; the argument here does not rely on access to that theorem's full proof, and no priority claim is made. Paper proof only, not Lean or externally refereed.
