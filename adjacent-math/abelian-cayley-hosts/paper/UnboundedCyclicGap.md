# The cyclic Cayley host gap is unbounded

**Source:** Souop–Bitjoka, [Induced Embeddings of Graphs into Abelian Cayley Graphs](https://arxiv.org/html/2609.01486v3#S12), arXiv:2609.01486v3 (Dec. 9, 2026), §12 Problem 7. Denote the smallest order of an Abelian (resp. cyclic) Cayley host containing G as an induced graph by η(G) (resp. η_cyc(G)). We prove η_cyc/η is unbounded even on connected Abelian Cayley graphs that already have an optimal elementary 2-group host.

## 1. Robust rigidity of a random elementary 2-group Cayley graph

Let H=F_2^k, n=2^k, and choose independent fair bits C_d for every d∈H\{0}. Form G on H by joining distinct x,y exactly when C_{x+y}=1.

**Lemma.** Fix 0<δ,ε<1. With probability tending to one as k→∞, every partial induced isomorphism f:D→H with |D|≥δn (an injective map preserving both edges and nonedges between distinct elements of D) agrees with a translation x↦x+d on at least (1−ε)|D| elements.

Proof. Suppose there were a bad f, with each displacement d=f(x)+x occurring at most (1−ε)|D| times. Put ℓ=ceil(K log₂ n), K≥max(16/ε,16/ε²). Sample ℓ distinct anchors x_i∈D without replacement. By the hypergeometric Hoeffding bound for each fixed d, the probability that the sample displacement frequency exceeds 1−ε/2 is ≤ exp(−ε²ℓ/2). A union bound over n values gives probability <1. Thus some choice of distinct anchors x_i and images z_i=f(x_i) has every displacement class at most (1−ε/2)ℓ.

For y∈D outside the anchors put z=f(y). All ℓ equations
```
C_{y+x_i} = C_{z+z_i}
```
must hold. Neither list uses index zero, and each list has distinct indices (the anchors and their images are distinct, and y,z are not among them). An equation is trivial iff y+z=x_i+z_i. So at least εℓ/2 comparisons are nontrivial. Model these comparisons as a multigraph on bit indices, with an edge for each equation (parallel edges allowed). Its maximum degree is at most two because each index occurs at most once in each list. In any nontrivial connected component, v≥2 and e≤v; requiring all its v independent bits equal costs v−1 independent equalities, at least e/2. Thus there are at least εℓ/4 independent constraints for a pair (y,z), with probability of all holding at most 2^{−εℓ/4}.

Across all m=|D|−ℓ nonanchor matched pairs, each bit index occurs in the left list of at most ℓ pairs (each fixed i determines y), and in the right list of at most ℓ pairs by injectivity of f. Each pair uses at most 2ℓ variables and conflicts on a variable with at most 4ℓ² other pairs. Greedily choose r=floor(δn/(10ℓ²)) pairs with pairwise disjoint variable sets, possible for large n. For specified anchors, images, and such an ordered r-pair list satisfying the combinatorial displacement constraints, independence gives probability at most 2^{−εℓ r/4}.

There are at most n^{2ℓ+2r} choices of those data, regardless of whether they extend to f; thus the probability that any offending f exists is bounded by
```
n^{2ℓ+2r}2^{-εℓr/4} ≤ 2^{(2ℓ−2r) log₂ n} → 0.
```
Here ℓ is logarithmic and r≫ℓ. Since an offending map necessarily gives one of the counted anchor/pair configurations, this proves the lemma simultaneously for all induced partial maps. □

The graph G is also connected with probability approaching one: disconnection means its connection set does not span H, so lies in one of the n−1 codimension-one vector subspaces; the probability for any given such subspace is 2^{-n/2}. Hence we may insist on connected instances.

## 2. A hypothetical small cyclic host gives too few three-term progressions

Fix C≥1, ultimately arbitrary. Let G as above satisfy the lemma for δ,ε to be chosen. Suppose an induced embedding φ:H→Z_N exists into some cyclic Cayley graph of order n≤N≤Cn, and write A=φ(H). For each h∈Z_N, translation by h of the host yields the induced partial isomorphism
```
D_h={x∈H: φ(x)+h∈A},  f_h(x)=φ^{-1}(φ(x)+h).
```
The sum over h of |D_h| is exactly n², counting ordered pairs of A.

For |D_h|≥δn the lemma gives an element d_h for which f_h(x)=x+d_h except on at most ε|D_h| exceptional elements of its domain. Consider an ordered proper 3-term progression a,a+h,a+2h in A (all three points distinct). Its two partial-map steps cannot both agree with the same translation d_h: two additions by d_h in H of exponent two return to the original point, contradicting distinctness and injectivity. Each exceptional domain element accounts for at most one progression in which it is the first step and one in which it is the second. Therefore the number of proper progressions over all large steps is at most 2εΣ_h|D_h|≤2εn². Over small steps it is at most Σ_{h:|D_h|<δn}|D_h|≤δnN≤δ Cn². Consequently the total is at most (2ε+δ C)n².

## 3. Roth's theorem supplies the contradiction, uniformly in cyclic order

Set α=1/C. Choose a constant integer M such that every subset of {0,...,M−1} of density ≥α/2 contains a proper three-term arithmetic progression, by Roth's theorem for integers. For sufficiently large N, consider each ordinary integer d from 1 to floor(N/M), and each a∈Z_N; the cyclic sequence a,a+d,...,a+(M−1)d has distinct terms because (M−1)d<N. Averaging over a, the mean number of terms in A is |A|M/N≥αM. At least αN/2 starting points for each d have at least αM/2 terms in A (otherwise even bounding all other counts at αM/2 and good counts at M gives a mean below αM). Each such sequence contains a proper 3-progression in A by Roth. Its step h=jd with 1≤j≤(M−1)/2 satisfies 0<h<N/2, so the three cyclic points remain distinct.

A fixed progression (start,h) produced this way has at most M² preimages (choose its first position i and its index-step j in the original length-M sequence; h=jd determines the ordinary integer d and then the starting point uniquely). Since floor(N/M)≥N/(2M) for large N, the number of distinct ordered proper cyclic 3-progressions in A is at least αN²/(4M³)≥αn²/(4M³). This includes no steps of order 1 or 2.

Now choose δ,ε>0 so small that δ C+2ε<α/(4M³). For sufficiently large k the lemma and connectedness hold simultaneously with positive probability, and their upper bound contradicts the Roth lower bound. Thus there is no such cyclic host of order ≤Cn. Since the original G itself is an Abelian Cayley graph on n vertices, η(G)=n, and η_cyc(G)/η(G)>C. As C was arbitrary, the ratio is unbounded. This resolves the boundedness question of Problem 7; a full characterization of exactly which graphs have ratio >1 is not claimed.

## Attribution and audit

The use of Roth's theorem and the averaging argument is classical; the novel proposed ingredient is partial-translation rigidity of the random elementary abelian Cayley host, via finite anchors and disjoint bit comparison constraints. The current arXiv version, subsequent Souop–Bitjoka arXiv:2611.38607 (which settles several finite examples), and actual WRS/TR/Transoperability/Omega/aiXiv/Hexagon/IIS/Luminary searches and ordinary author/title/theorem searches on 2026-12-27 found no matching unbounded-ratio proof. A further database full-page search was unavailable and is not treated as negative evidence. This is a candidate paper proof subject to external review, not a global novelty guarantee.