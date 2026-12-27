# Fault-tolerant power domination for arbitrary joins and P4-sparse graphs

**Candidate complete realization of the explicit final §6 research extension** of Digrazia–Lucci–Tolomei, [*Structural characterizations and algorithmic results for the fault-tolerant power dominating set problem*, arXiv:2612.39908v1](https://arxiv.org/html/2612.39908v1#S6). Unlike the fixed-k bounded-clique-width result in the paper, this algorithm handles variable k and computes all fault levels in O(n²) arithmetic operations from the modular decomposition, including optimal-set recovery. The two connected directions are conservatively counted together.

Write γ^k(G) for minimum k-fault-tolerant power domination number, with value ∞ if infeasible. A fort is a nonempty vertex set F whose outside vertices have either zero or at least two neighbors in F. Use the paper's Proposition 3.1: S is a k-FPDS iff |S∩N[F]|≥k+1 for all forts. We set γ^k(∅)=0 for every k≥0.

## 1. A threshold parameter and exact join formula

Let τ_t(G) be the minimum cardinality of a set meeting N[F] in at least t vertices for all forts F with |F|≥2; set τ_t=0 for t≤0. Let I be the isolated vertices of G, z=|I|, and H=G−I. For t≥1 define b_z(t) as 0 if z≤1; if z≥2 define b_z(1)=z−1, b_z(2)=z, and b_z(t)=∞ for t≥3. Then
```
τ_t(G) = γ^(t−1)(H) + b_z(t).
```
Every fort with a nonempty intersection with H restricts to a fort of H, which has size≥2 because H has no isolated vertices. Its neighborhood includes that of the restricted fort; conversely every fort of H is such a fort of G. All other nonsingleton forts are made of at least two isolates, the minimal neighborhoods being every isolated pair. Their constraints separate from the H constraints, giving exactly the formula.

For nonempty G_1,G_2, Lemma 4.1 in the source says exactly that unmixed forts of the join are nonsingleton forts of an operand, with the other entire operand added to their neighborhood; all mixed forts have full vertex neighborhood. The whole vertex set is a fort. Consequently
```
γ^k(G1 ⊕ G2) = min {a+b :
  0≤a≤|G1|, 0≤b≤|G2|, a+b≥k+1,
  a≥τ_(k+1−b)(G1), b≥τ_(k+1−a)(G2)}.
```
Every feasible pair allows independent optimal partial selections in both operands followed by arbitrary padding to a,b; conversely the inequalities are necessary. An empty minimum is ∞. No exception for two singleton operands is needed.

For fast computation at fixed k, let q(a)=max{0≤t≤n:τ_t(G1)≤a} where n is the final graph order, using τ_0=0. For fixed a the smallest possible b is
max(0,k+1−a,k+1−q(a),τ_(k+1−a)(G2)).
Discard if b>|G2|. The monotone inverse array q can be prepared by a single scan; to keep per-node bound use t≤|G1| plus a sentinel covering all demands≤n if all nonsingleton constraints are vacuous (in particular singleton operands). Scan the smaller operand's a values. All needed thresholds are obtained from the children's γ ladder and isolate counts.

## 2. Exact spider constraints

Take a spider as in §5, legs S={s_i:i≤t}, clique K={k_i:i≤t}, head R; t≥2. Thin means s_i adjacent only to k_i, thick means s_i adjacent to K−{k_i}. Thick t=2 can be relabeled thin. Let z be the number of isolates in the induced head R, and H=R−I(R).

For a proposed selection, write a,b for its counts in K,S, u,v for the counts in I(R),H; c=u+v. For ℓ≤t put m_ℓ(b)=max(0,b−(t−ℓ)), the minimum number of selected legs in any ℓ-subset of legs. Define d=k+1−a. For nonpositive d the head demand is zero. For positive d the head base constraints are
```
u ≥ b_z(d),   v ≥ γ^(d−1)(H)
```
with the empty-head/core and ∞ conventions above.

The complete additional conditions are as follows (all sizes must fit their respective sets).
* Thin, R empty: m_2(b)≥d.
* Thin, R nonempty: c+1_{b=t}≥d, and if z>0, b+1_{u=z}≥d.
* Thick, t≥3: m_3(b)≥d; if z>0, m_2(b)+1_{u=z}≥d; if t=3, c+m_2(b)≥d.

These conditions involve only the specified counts and a head FPDS. We justify necessity and sufficiency by an exhaustive neighborhood classification, not by enumeration.

### Forts disjoint from K

Put F_R=F∩R. If |F_R|≥2 then F_R is a fort in the induced head since no vertex of K lies in F and legs have no head neighbors. Its neighborhood in the spider includes K∪N_R[F_R]. Conversely F_R alone is a fort of the spider because every clique vertex sees at least two head vertices in F_R; thus these neighborhoods give exactly the head base threshold τ_d(R).

If |F_R|=1, its sole head vertex r is an isolate in R. In a thin spider each clique vertex sees the one head vertex and hence must see its own leg in F as well. The minimal neighborhood is K∪S∪{r}, attained by F=S∪{r}. In thick t≥3, to ensure every clique vertex has at least one adjacent leg in F, at least two distinct legs are necessary and sufficient. The minimal neighborhoods are K∪{two legs}∪{r}, all attained. These give the stated singleton-isolate constraints, since the minimum selection among single isolated head vertices is 1 precisely if all z are selected.

If F_R is empty, a nonempty fort of legs is impossible in a thin spider: a selected leg would be the unique F-neighbor of its matching clique vertex. In a thick spider it needs at least three legs, and any three suffice (one or two would leave a clique vertex with exactly one neighbor). Thus the minimal neighborhoods are K∪{three legs}, giving m_3(b)≥d.

### Forts meeting K

In a thin spider, for each selected clique vertex in F its matched leg must be in F, or that outside leg sees exactly one neighbor. If F meets at least two clique vertices, its neighborhood contains K∪R∪{two matched legs}; every such minimal neighborhood is attained by taking the corresponding two clique and two leg vertices. If F meets just k_i and R is empty, each other clique vertex must see its own leg in F to avoid exactly one neighbor, and the neighborhood is the full vertex set. If R is nonempty the neighborhood contains K∪R∪{s_i}, and every such minimal neighborhood is attained by F={k_i,s_i}∪R: the other clique vertices see at least two neighbors. These single-leg neighborhoods dominate the two-leg constraints when R is nonempty, and their minimum selected count is a+c+1_{b=t}.

In a thick spider (t≥3), whenever F meets two or more clique vertices, every leg has a neighbor in F, and N[F] is the full graph. If F meets exactly k_i, every leg other than s_i must lie in F. The minimal neighborhood is K∪R∪(S−{s_i}), attained by F={k_i}∪(S−{s_i})∪R; every outside clique vertex sees at least two F-neighbors. For t≥4 it contains a triple-leg neighborhood already handled; for t=3 all corresponding two-leg neighborhoods give c+m_2(b)≥d. The full neighborhood constraints in all cases are redundant because the listed minimal neighborhoods are subsets of the whole graph. This completes the proof of the conditions.

## 3. Optimize the counts and dynamic programming

For fixed a,b choose initial minima u_0=b_z(d), v_0=γ^(d−1)(H) when d>0, and 0 otherwise. If z>0 in the thin nonempty-head case, the condition b+1_{u=z}≥d either requires no extra constraint (b≥d), requires u_0=z (b=d−1), or is infeasible. In the thick case replace b by m_2(b). In thin nonempty-head case set C=d−1_{b=t}; for thick t=3 set C=d−m_2(b); otherwise C=0. The optimal head size is c=max(u_0+v_0,C,0) if u_0≤z, v_0≤|H| and c≤|R|, because one may pad any feasible head sets to c. Test the remaining thin/thick inequalities. Minimization of a+b+c over the feasible counts is exact.

One may scan all (a,b), already giving a polynomial algorithm. For the stronger quadratic bound over all fault levels, at each fixed a only constantly many b values matter:
* Thin R empty: for d≤0 use b=0; for 1≤d≤2 use b=t−2+d; for d>2 no solution.
* Thin R nonempty: if z=0, try b=0,t; otherwise b=max(0,d−1), max(0,d), t, discarding out-of-range candidates. These are the minimum b for each regime of the isolate test and b=t flag.
* Thick: if d>3 infeasible; otherwise try b_0=0 for d≤0 and b_0=t−3+d for 1≤d≤3, together with t−1,t. The triple test imposes b≥b_0; the pair test and size bound depend only on m_2(b) (0,1,2), so the chosen candidates include the minimum feasible b of every regime.

This gives O(t) arithmetic operations per k after reading head γ values. Store at every modular decomposition node its order, isolate count, γ^k for all k=0,...,n_x−1, and the corresponding γ ladder for the graph minus isolates. A larger fault demand is infeasible on a nonempty ordinary graph; on an empty graph use zero. Disjoint union adds the child values for the full graphs and separately their nonisolated cores; isolates add as well. A leaf is an isolate with γ^0=1 and empty core. A nonempty join or spider is connected without isolates, so the core and full values coincide; apply the formulas above.

The source states the linear-time construction of the P4-sparse modular decomposition and its representation by union, join, and spider nodes. Binarize unions and joins. For a join node with operand sizes n_1,n_2, computing all n_x levels costs O(n_x min(n_1,n_2))≤O(2n_1n_2); the sum of n_1n_2 over binary joins is at most the number of leaf pairs, charged to their distinct lowest common ancestor. For spiders the total is O(Σ_x n_x t_x)≤O(n²), since the 2t_x spine vertices of distinct spider nodes are disjoint. Storage and other linear-per-node work cost O(Σ n_x)=O(n²). Thus all fault levels are computed in O(n²) arithmetic operations, including the variable-k case. Store choices and backtrack to reconstruct optimal sets from the selected counts, padding arbitrarily where permitted; reconstructing any one optimum is also within the bound.

## Scope and audit

The explicit last paragraph of §6 proposes both extending the exact join formulas to larger k and using them for efficient cograph/P4-sparse algorithms. Both are obtained, and counted conservatively as one related extension. This is not a claim of a linear-time algorithm for every k or a solution on all graph classes; the known fixed-k LinEMSOL technique and fort characterization are credited. The proof's local formulas additionally passed independent finite checks on 42,750 join cases and 49,200 spider selections, only as auxiliary verification of the general reasoning.

Current sole arXiv v1, WRS paper and answer indexes, TR, Transoperability, Omega, IIS, Luminary, and targeted public academic and author queries were checked; no matching arbitrary-k join/spider algorithm found. An earlier multiplicity-based PMU model and the WRS-P012215 result are distinct and not claimed new. Bounded source audit, external review pending.
