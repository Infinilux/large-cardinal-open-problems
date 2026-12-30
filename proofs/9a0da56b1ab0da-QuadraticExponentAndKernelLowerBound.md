# Tight parameter dependence and a kernel lower bound for reversible f-Critical Set

**Literature audit:** Zixuan He, [WRS-P005017-v1, 10 December 2026](https://worldresearchstate.com/research/papers/WRS-P005017/v/1/), already proved the k-only polynomial kernel lower bound, even with stronger graph restrictions. Section 4 below is an independent alternate derivation, not counted as a new solution. Sections 1–3 and 5 are separately subject to novelty audit.

Source: Marcilon–Silva, [Parameterized complexity of the f-Critical Set problem](https://arxiv.org/abs/2511.11546v4), §5, Discrete Applied Mathematics 388 (2026), 222–236, [DOI](https://doi.org/10.1016/j.dam.2026.03.040). The section explicitly asks for improved parameter dependence and whether parameter k alone permits polynomial kernels. We give an algorithm, a matching exponential-order lower bound under ETH, and rule out polynomial kernels under the standard NP ⊄ coNP/poly assumption. External review pending.

For positive thresholds, a set S is critical iff
    |N(v)∩S| >= f(v) for v∉S, and
    |N(v)∩S| >= d(v)-f(v)+1 for v∈S.
Indeed these guarantee all ones in one step and afterwards. Reject any threshold zero.

## 1. Deterministic 2^{O(k²)} polynomial(n) algorithm

Let F={v:f(v)>k}, forced selected. Reject if |F|>k. Let L={v∉F:d(v)<=2k−2}, containing every possible additional selected vertex: at most k−1 selected neighbors and at most f(v)−1<=k−1 unselected neighbors. Thus seek S⊆L of size <=k−|F| to add to F.

For v∉F let r_v=f(v)−|N(v)∩F|, and retain positive demands in B. Every unselected v∈B needs r_v neighbors in S. In a solution, sum of these demands over unselected v is at most (2k−2)|S| by summing degrees of S. Selected members of B each have r_v<=k, so total demand sum over B is <=3k². Reject if larger. For v∈F require t_v=max(0,d(v)−f(v)+1−|N(v)∩F|) neighbors in S. Reject any t_v>k. Sum of t_v is <=k². All capped demand vectors therefore have at most ∏(r_v+1)∏(t_v+1)<=2^{4k²} possibilities.

Use a binary universal family on L for sets of size <=2k², of size 2^{O(k²)} log n (standard splitters, Naor–Schulman–Srinivasan), guaranteeing a coloring with S green and every neighbor of S in L-S red, since |S union N_L(S)|<=k(2k−1). For completeness a simpler enumeration also fits the target bound: number L by integers <n; for any such set of at most 2k² indices the product of pairwise nonzero differences has at most binom(2k²,2) ceil(log₂ n) distinct prime factors. One of the first that many plus one primes makes reduction modulo p injective on this set. Enumerate these primes and all subsets of at most k residues to color green. Using the standard polynomial bound for the size of the jth prime, this is at most poly(k,log n)^{O(k)} = 2^{O(k log k)} n^{O(1)} colorings (maximize x^{O(k)}e^{-x} with x=log n). Handle n=1 directly.

For each coloring use the connected components of the induced green graph in G[L] as items. A selected green component C must satisfy |C|<=k−|F| and, for each v∈C, |N(v)∩(F∪C)|>=d(v)−f(v)+1; discard it otherwise. Distinct green components have no edges between them. Define item contributions to each B demand: r_v if v∈C, and min(r_v,|N(v)∩C|) otherwise. Define F contributions min(t_v,|N(v)∩C|). A 0-1 knapsack DP caps all demand coordinates at their targets, and tracks total selected size. Accept if all demands filled within budget.

For any DP success the union of chosen components with F meets all selected and unselected vertex conditions, by item tests, additivity of contributions and automatic satisfaction outside B∪F. Conversely in the good coloring for any genuine solution S, it is precisely a union of whole green components (all external neighbors red), each passing the selection test, and their aggregate demands are exactly satisfied. Hence correctness in both directions. The state space and coloring count give the asserted deterministic bound.

## 2. Reduction from Set Cover with small maximum set size

Let U be a nonempty universe, A a set family covering U, b a positive budget, and M=1+max_{A∈A}|A|. Construct a vertex v_A per candidate, an element vertex x_u per element, incidence edges x_u v_A, and M common roots r_i adjacent to every candidate. Set f(r_i)=d(r_i)+1, f(v_A)=M, f(x_u)=1, budget K=M+b. The graph is simple bipartite and connected (assuming every element has an incidence; trivial degenerate instances can be decided separately); all thresholds meet 1<=f<=d+1.

All roots must be selected. Every candidate is stable regardless of selection: if unselected it has M selected roots; if selected it has <=|A|<M unselected neighbors. An unselected element needs a selected adjacent candidate; a selected element must have all neighboring candidates selected since its threshold is one. Since each element has a neighbor, the selected candidates of any critical set thus cover U and number at most b. Conversely choose the roots and a set cover's candidates; all elements unselected turn to one. Equivalence follows.

## 3. ETH-optimal exponent

Start from sparse 3SAT on N variables and O(N) clauses, hard in 2^{o(N)} time under ETH by sparsification. Split each variable's occurrences into distinct copies and add a cycle of binary implications requiring all copies equal; each copy then occurs at most three times, the new size N' is O(N), and satisfiability is unchanged. Partition the copies into b=ceil(N'/q) blocks of size <=q=ceil(sqrt(N')). Construct a Set Cover universe comprising every clause and one slot element for every block. Each candidate is an assignment to a single block, covering its slot and every clause for which it makes some literal true. There are <=b 2^q candidates, and each covers at most 3q+1 elements. The budget b requires exactly one assignment per slot, and covers all clauses exactly when the formula is satisfiable.

Apply Section 2, with M<=3q+2 and K=M+b=O(sqrt(N')). The constructed graph has size and construction time 2^{O(sqrt(N))}. A 2^{o(k²)} polynomial(n) algorithm would now solve sparse 3SAT in 2^{o(N)}, contradicting ETH. Hence the exponent order of our algorithm is optimal under ETH, even on connected simple bipartite graphs.

## 4. Polynomial kernel/compression lower bound

We give an OR-cross-composition of NP-hard Set Cover into the parameter k alone. Group input instances by their common universe size n and budget b with 1<=b<=n (polynomial equivalence relation; relabel universes [n]). Handle trivial exceptions directly. For t inputs, new candidates are all triples (slot j∈[b], instance i∈[t], set A from instance i). Every candidate covers its slot point and the original elements of A in a single common universe [n].

In addition, for every consecutive pair j,j+1 and every bit of the binary instance label (length ceil(log₂ t)), introduce two points α,β. A slot-j candidate covers α if its bit is zero, β otherwise. A slot-(j+1) candidate covers β if its bit is zero, α otherwise. No other slots cover that pair's points. With budget b and all slots required, exactly one set per slot is chosen. Both points covered iff the two instance bits agree. Hence all chosen candidates refer to one and the same original instance, and cover [n] iff that instance has a cover of size <=b (repeat or pad selected sets across slots when necessary). This proves the OR equivalence. The universe size is n+b+2(b−1)ceil(log₂ t), polynomial in maximum input length plus log t.

Apply Section 2 with M<=1+universe size, ensuring K is polynomial in maximum input length plus log t. All constructions take polynomial time in the sum of input lengths. A missing universe incidence means the composite Set Cover instance is an immediate NO, so output a fixed NO graph instead; a trivial YES can likewise be handled separately. Thus this is an OR-cross-composition in the standard sense of [Bodlaender–Jansen–Kratsch, Cross-Composition, arXiv:1206.5941](https://arxiv.org/abs/1206.5941). Their theorem precludes a polynomial kernel (even polynomial compression into an NP language) unless NP⊆coNP/poly. This conclusion uses the stated standard complexity assumption, not a claimed unconditional separation.

## 5. Approximation lower bound (partial answer to the additional direction)

The Set Cover gadget also gives a transfer of approximation hardness. For original Set Cover with m elements, share the same M forced roots across t disjoint copies of the candidate/element part. Roots are adjacent to all candidates, with degree-plus-one thresholds; all other thresholds unchanged. The exact optimum is M+t OPT_SC, since each copy must supply a cover and selecting element vertices cannot reduce this number. From any critical solution of size <=ρ(M+t OPT_SC), extract the selected candidates of its smallest copy. This is a valid original cover of size at most

    ρ OPT_SC + (ρ−1) M/t.

Taking t=M m makes the additive term at most (ρ−1)/m. The graph size is polynomial in the Set Cover input size. Consequently an o(log |V(G)|)-factor polynomial-time approximation would yield an o(log input-size)-factor for Set Cover on the classical logarithmic-hardness instances, contradicting [Dinur–Steurer (STOC 2014), arXiv:1305.1979](https://arxiv.org/abs/1305.1979) unless P=NP (one may use the polynomial-size hard instance families). In particular no constant factor approximation exists under that assumption. This is a lower bound, not a matching upper bound for the general optimization problem.
