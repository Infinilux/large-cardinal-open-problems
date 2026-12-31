# When are Scott spaces of lower semicontinuous functions topological or locally convex cones?

**Source and scope.** Jean Goubault-Larrecq, [When is ℒ(X) locally convex? topological? (March 2025), Questions 1 and 2](https://topology.lmf.cnrs.fr/when-is-%E2%84%92x-locally-convex-topological/), asks for criteria for these properties and explicitly asks for counterexamples to either. Giam–Ho, [Local compactness in spaces of open sets and of lower semicontinuous functions, arXiv:2612.46065v2, Corollary 9.6 and Remark 9.7](https://arxiv.org/pdf/2612.46065v2#page=25) give additional sufficient conditions for Question 2, but not a characterization. We give an exact criterion for topological cones on arbitrary X and simple exact characterizations of both properties for all regular spaces (no Hausdorff axiom needed), as well as a countable zero-dimensional counterexample to both. For nonregular X the local-convexity criterion below is necessary, not asserted sufficient.

Write P=O(X) with its Scott topology, L=ℒ(X) the pointwise ordered dcpo of lower semicontinuous functions to [0,∞], with Scott topology. A Scott-open family A⊂P is an upper set inaccessible by directed unions. Write ℓ_t(f)={f>t} and 1_U for an open-set indicator. Both ℓ_t:L→P and U↦1_U:P→L preserve directed suprema and are monotone, hence Scott-continuous. The Isbell topology on L is the initial topology of all the ℓ_t, t≥0 (equivalently rational t≥0). A space is **infraconsonant** if every nonempty Scott-open A⊂P admits a nonempty Scott-open B⊂P with U∩V∈A whenever U,V∈B.

Define the following condition, expressed purely in terms of the topology of X:

(W) For every Scott-open A⊂P, U∈A and 0<p<1 there exists a Scott-open B⊂P containing U such that for all finite lists V₁,…,V_m∈B and real a_i≥0 summing to one,

    {x : Σ_i a_i 1_{V_i}(x)>p} ∈ A.

These weighted voting sets are open, being finite unions of finite intersections.

**Theorem A.** For arbitrary X the following are equivalent:
1. L is a topological cone.
2. P is a topological lattice for its Scott topology, and the Scott and Isbell topologies on L coincide.
3. P is a topological lattice and, for every n≥1, the Scott topology of the lattice of decreasing n-tuples of opens is the subspace topology inherited from the topological product P^n.

For regular X these are also equivalent to infraconsonance.

**Theorem B.** For arbitrary X, local convexity of L implies (W). For regular X local convexity of L is equivalent to (W). In particular, local convexity implies the topological cone property for regular X.

## 1. The finite-level criterion

Let C_n be the lattice of tuples (U₁⊇⋯⊇U_n) of opens, ordered coordinatewise. It is a dcpo with coordinatewise directed joins. The maps

    S_n(U₁,…,U_n)=Σ_i 1_{U_i},        R_n(f)=(ℓ_0(f),…,ℓ_{n−1}(f))

are Scott-continuous, with R_n S_n=identity on C_n. In particular the Scott topology of C_n contains its topology inherited from P^n.

Suppose L has jointly continuous addition. Scalar multiplication is already known to be jointly continuous for this semitopological cone (as in the source). The formulas

    U∪V=ℓ_0(1_U+1_V),       U∩V=ℓ_1(1_U+1_V)

show that P is a topological lattice. Moreover S_n is continuous for the topology inherited from the product P^n, since it is the sum of n continuous indicator maps. For each Scott-open H⊂C_n, its preimage under R_n is Scott-open in L and S_n^{-1}(R_n^{-1}(H))=H. Thus the two topologies on C_n agree, proving 3.

Assume 3. To prove Scott equals Isbell on L, approximate f by dyadic steps

    Q_m(f)=2^{−m} Σ_{i=1}^{m2^m} 1_{ℓ_{i2^{−m}}(f)}      (m≥1).

These increase pointwise to f, including where f=∞. (Each selected coarse threshold gives two selected finer thresholds; the truncation height grows.) If f∈W with W Scott-open, take m such that Q_m(f)∈W. The map f↦the decreasing tuple of these finitely many ℓ-level sets is continuous for the Isbell topology into C_{m2^m} with its subspace product topology, which equals its Scott topology by assumption. Multiplication by 2^{−m} composed with S_{m2^m} is Scott-continuous. Hence Q_m^{-1}(W) is an Isbell-open neighborhood of f contained in W, because Q_m≤identity. The reverse inclusion of the topologies holds by Scott continuity of all ℓ_t. This proves 2.

Assume 2. In the Isbell topology the composition (g,h)↦ℓ_t(g+h) is continuous: this open set is the union of ℓ_t(g), ℓ_t(h) and

    ℓ_q(g)∩ℓ_r(h)    (q,r>0 rational, q+r≥t).

The equality follows by choosing rational q<g(x), r<h(x) with q+r≥t whenever both values are positive and their sum exceeds t. Finite unions of these sets give continuous P-valued maps using the topological lattice operations. Their directed union is continuous as well: the inverse image of a Scott-open upper family is the union of the inverse images for finite unions. Hence every level map of the sum is continuous and the initial topology on L proves joint addition. This completes the three-way equivalence for arbitrary spaces.

## 2. Regular spaces: infraconsonance suffices

Joint continuity of meet on P implies infraconsonance by taking product neighborhoods of (X,X), then intersecting the two neighborhoods. Thus Theorem A's conditions imply infraconsonance for any X.

Conversely assume X regular and infraconsonant. We prove the stronger fact that for *every finite n* the Scott topology on the full order product P^n is the product of the Scott topologies. Let T be Scott-open in P^n and (A₁,…,A_n)∈T. By regularity, finite unions of opens whose closures are contained in A_i form a directed family with union A_i. Scott openness therefore gives (B₁,…,B_n)∈T with each closure cl(B_i)⊂A_i. Put

    H={V∈P : (V∩B₁,…,V∩B_n)∈T}.

This is Scott-open because intersecting with the fixed B_i preserves directed unions, and X∈H. By applying infraconsonance repeatedly, choose a nonempty Scott-open family C such that the intersection of any n members of C lies in H: iterating the binary property yields 2^k intersections, and repeat members to reach n whenever 2^k≥n.

For each i, the map V↦V∪(X\cl(B_i)) preserves directed unions and sends A_i to X. Its preimage N_i of C is a Scott-open neighborhood of A_i. Given V_i∈N_i set W=∩_i(V_i∪(X\cl(B_i))). Then W∈H and W∩B_i⊂V_i for each i. Since T is upper, (V_i)_i∈T. This gives the required product neighborhoods; the other inclusion is always true.

The Scott topology of the decreasing tuple lattice C_n is the product subspace topology too: the sorting retraction (V₁,…,V_n)↦(V₁,V₁∩V₂,…,∩_{i≤n}V_i) from P^n onto C_n preserves directed joins and is identity on C_n. Therefore its continuous inclusion and retraction identify the subspace topology. Union and intersection on P preserve directed suprema of pairs, so the case n=2 proves joint continuity. Theorem A now gives the converse in the regular case. This extends the top-point product criterion of Jordan–Mynard, [Core compactness and diagonality in spaces of open sets, Theorem 13](https://arxiv.org/abs/1011.3574), using regular shrinkings.

## 3. Convex neighborhoods: necessity and an upper convex hull lemma

Suppose L is locally convex. Given U∈A and 0<p<1, the Scott-open set ℓ_p^{-1}(A) contains 1_U. Choose a convex Scott-open neighborhood W of 1_U inside it. Then B={V:1_V∈W} is Scott-open containing U. For any finite convex combination of these indicators, convexity puts that combination in W, so its p-level set belongs to A. This is precisely (W). Taking p=1/2 and a₁=a₂=1/2 proves infraconsonance.

**Lemma.** On a regular space X, the upward closure of the convex hull of any Scott-open W⊂L is Scott-open and convex.

Convexity and upwardness are immediate from monotonicity of addition and scalar multiplication. For directed inaccessibility let a directed family h_d have supremum h in this upper hull. Write h≥Σ_j a_j f_j with positive a_j summing to one and f_j∈W. By regularity, each f_j is the directed supremum of finite step functions of the form u_j=max_i t_i 1_{U_i}, with t_i>0 and cl(U_i)⊂{f_j>t_i}. Indeed every strict lower value at a point has such a local support; take finite maxima, including zero. Choose such u_j∈W by Scott openness. Set v_j=max_i t_i 1_{cl(U_i)}, a bounded upper semicontinuous function, with v_j≤f_j and strict inequality wherever v_j>0. Write v=Σ_j a_j v_j, bounded and upper semicontinuous. Then h>v wherever v>0. The sets G_d={h_d>v} are open, directed and cover {v>0}. For each j, the lower semicontinuous functions u_j 1_{G_d} form a directed family with supremum u_j (this notation means restriction to G_d with value zero outside). Hence at some common d they all lie in W. On G_d their weighted sum is ≤v<h_d, off G_d it is zero. Thus h_d lies in the upper convex hull. This proves the lemma.

## 4. Sufficiency of (W) on regular X

If (W) holds, X is infraconsonant by U=X, p=1/2, two equal weights, so Theorem A gives the Isbell topology on L. Let f belong to a subbasic neighborhood ℓ_r^{-1}(A). Choose s>r with ℓ_s(f)∈A, possible since as s decreases to r these sets form a directed union equal to ℓ_r(f). For r>0 use (W) at U=ℓ_s(f) and p=r/s to obtain B. For r=0 use B=A: any positive-weight member already lies in A, and its union with the others also lies in A.

The Scott-open W=ℓ_s^{-1}(B) contains f. For a finite convex combination h=Σ_j a_j g_j, g_j∈W, put V_j=ℓ_s(g_j). Then

    ℓ_r(h) ⊇ {x : Σ_j a_j 1_{V_j}(x)>r/s} ∈ A.

This includes the r=0 case by the chosen B. Upperness of A gives ℓ_r(h)∈A, and the same holds for any function above h. The upper convex hull lemma supplies a convex Scott-open neighborhood of f inside ℓ_r^{-1}(A). Finite intersections of these neighborhoods are convex and open, and the Isbell topology is generated by these subbasic sets. This proves local convexity and finishes Theorem B.

## 5. A countable, zero-dimensional simultaneous counterexample

Take the countable prime space X={∞}∪(N×N), with every grid point isolated and neighborhoods of ∞ containing all but finitely many rows' cofinite tails. This is the Arens (prime contour) space of Dolecki–Mynard, [When is the Isbell topology a group topology?, Example 3.7](https://arxiv.org/pdf/1002.2886#page=9), where it is proved not infraconsonant. Its basic neighborhoods at ∞ are clopen and it is Hausdorff, hence zero-dimensional and regular. By the necessary implications of Theorems A and B (or directly applying addition and midpoint averaging to open-set indicators), L(X) is neither a topological cone nor locally convex. Thus both existence questions have negative answers to universal validity even among countable zero-dimensional Tychonoff spaces. No newly constructed Arens-type space is claimed; the transfer to Scott cones is the content here.

## Scope and priority

The finite-chain criterion for arbitrary spaces does not presuppose core-compactness or local compactness of O(X). On regular spaces it reduces to the entirely open-set condition of infraconsonance, and the weighted strengthening (W) precisely distinguishes local convexity in the same class. In particular this covers all Tychonoff spaces in the original function-space setting. The original questions include general nonregular spaces; only the topological cone question receives a complete criterion there. The Isbell-group theorem of Dolecki–Mynard concerns continuous real-valued functions, and Jordan–Mynard's at-(X,X) product theorem and the existing sufficient conditions of Giam–Ho are credited. Searches for the two exact Goubault-Larrecq questions and infraconsonance/Scott LSC cone relations did not locate this characterization; this is a bounded priority check, not peer review.

**Internal v1.3 assessment:** K=4.0 (Scott cone topology at the intersection of domain theory and function spaces), A=4.7 (arbitrary-space Question 2 criterion, exact regular-space answer to both questions, and both counterexamples; nonregular sufficiency in Question 1 remains open), I=4.4 (replaces sufficient core-compactness/consonance conditions with exact open-family tests), D=3.9 (ties Isbell-topology agreement, all finite Scott products and convexification to the cone question; separately resolves the counterexample and local-convexity directions), T=4.5 (finite-level reduction for all spaces and upper convex hull lemma for all regular spaces). Effective A=4.7; total 4.30/5. Candidate paper proof.
