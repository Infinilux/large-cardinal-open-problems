# Effective Følner sequences: sharp index classification and pointed-modulus degree cones

**Source.** Duda–Ivanov, [Computable Følner sequences of amenable groups, arXiv:2509.11806v2, §§4.1–4.2](https://arxiv.org/html/2509.11806v2#S4). Theorem 4.1 establishes the Π³⁰ upper bound and hardness for ⊕ω Z. Section 4.2 expressly anticipates extensions of its slow-convergence construction to other computable groups; Theorem 4.3 concerns Z with symmetric intervals. We establish its literal extension to every infinite computable amenable group and every computable Følner sequence, and give sharp index and pointed-modulus degree classifications. This is an explicit generalization direction, not a numbered open question.

Let G be a computable group, F=(F_j) a total computable sequence of nonempty finite sets, ε_g(E)=|E\gE|/|E|. Følner means ε_g(F_j)→0 for all g. If G is infinite then |F_j|→∞: given K choose K+1 distinct d_i; if |F_j|≤K and all ε_{d_i}<1/K then d_iF_j=F_j, impossible since the K+1 translates of any point in F_j are distinct. In an infinite amenable G, given finite S,D, N and rational ε>0 there is a finite E containing S, with |E|≥N and ε_d(E)<ε for d∈D. Take sufficiently many pairwise disjoint right translates of an ε/2-Følner set for D avoiding S, and add S, using the boundary union bound. All finite conditions are decidable; in particular one can effectively choose nested, exhausting H_s with |H_s|≥s and defects <1/s for the first s elements.

## 1. Sparse blocks

Fix nested nonempty finite D_e with |D_e|→∞. At stage s when a label e and target time t are received, let P be all previously selected points and B the union of the first s group elements and D_e^{-1}D_e P. Search n>t with |F_n|≥2|B|+1. Greedily take a maximal K⊂F_n\B such that no distinct x,y∈K satisfy x∈D_e^{-1}D_e y. Each selected point removes at most |D_e|² candidates, so

    |K|≥(|F_n|−|B|)/|D_e|²≥|F_n|/(2|D_e|²).

Insert K. When only finitely many stages receive each bounded label e, the union X is computable: later stages cannot insert any of the first s elements. Given the index of an element, simulate the construction through that stage (and allow any finite initial block).

For each L remove the finitely many blocks with e<L and any initial block, leaving X_L. The sets dX_L, d∈D_L, are pairwise disjoint: this follows inside a block by separation and across blocks by the exclusion D_e^{-1}D_e P at the later stage and nesting. For every nonempty finite E,

    |D_L| |X_L∩E| ≤ |D_L E| ≤ |E|+Σ_{d∈D_L}|dE\E|.
    |X∩E|/|E| ≤ |X\X_L|/|E|+1/|D_L|+Σ_{d∈D_L}ε_d(E)/|D_L|.

Along any left Følner sequence, the limsup is at most 1/|D_L|; let L→∞. In fact every left invariant mean gives X measure zero by the pairwise disjoint translates of X_L and the fact that finite sets have measure zero. Thus X has zero upper Banach density.

To extend Theorem 4.3 literally, take one block per k≥2 with label k, D_k the first max(1,floor(sqrt(k/2))) group elements, t=f(k). Then at n>f(k) its density is at least 1/(2|D_k|²)≥1/k. For k=1 choose any n>f(1) and insert F_n as a finite initial block before the others. This proves the claimed extension for every total computable f.

## 2. Exact pointed convergence moduli

For computable X with μ_i=|X∩F_i|/|F_i|→0, define M_X(k)=min{j≥0:∀i>j μ_i<1/k}, k≥1. This is max({0}∪{i:μ_i≥1/k}). The relation Bad_X={(k,j):∃i>j μ_i≥1/k} is c.e. and Turing equivalent to M_X. Thus M_X has a c.e. degree.

For a c.e. set A use one sparse block upon entry of each e∈A, dovetail enumeration and queue at most one event per successive stage (fairly and without repetitions). Use D_e the first e+2 group elements and t at least the stage at which the entry occurs. If e enters, its selected n>t has density μ_n≥1/(2(e+2)²). Therefore M_X(2(e+2)²) bounds the entry stage of e, if any. Simulate the enumeration of A to that bound to decide e∈A. Hence A≤_T M_X, and A=0' gives M_X≡_T0' for every prescribed computable Følner sequence.

If the given F has an A-computable convergence rate for finitely many defects and an A-computable size-to-infinity rate, the construction also yields M_X≤_T A. On input k choose L with |D_L|≥4k. Use A to decide which e<L enter and simulate until their blocks are inserted, computing the finite set C=X\X_L. Using the size and defect rates, find j so that all i>j satisfy |F_i|>4k|C| and ε_d(F_i)<1/(4k) for all d∈D_L. The displayed bound in §1 gives μ_i<1/k. Evaluate the finitely many μ_i with i≤j exactly and take the last violation (or 0).

**Cone theorem.** For every c.e. degree a, there is a computable Følner sequence on every infinite computable amenable G whose set of degrees of M_X for nonempty computable zero-density test sets X is exactly the c.e.-degree upper cone above a. Moreover every degree in the cone is realized by a computable X of zero upper Banach density.

Choose a c.e. A∈a and nested exhausting H_e as above (define H_0 separately). Construct F^A_s=H_s on dummy steps, except that each entry e into A produces one queued exceptional term H_e at some step s≥entry stage. Because each e is used at most once exceptionally, the H-indices of terms tend to infinity; F^A is Følner and its sizes tend to infinity. The convergence and size rates are A-computable: for an H-index threshold L decide e<L with A, simulate to their last exceptional step and take the maximum of this step and L.

For any nonempty computable X with μ_s(X)→0, choose x∈X. For all sufficiently large e, H_e contains x. If such an e enters A the exceptional step s has μ_s(X)≥1/|H_e|, so M_X(|H_e|)≥s≥its entry stage. This computes A, hardcoding just the finitely many exceptional small e. Conversely for any c.e. degree b≥a take a c.e. B∈b, and use the sparse-block construction driven by entries into B with a fixed singleton initial block for nonemptiness. The lower bound yields B≤_T M_X and B-computable rates give M_X≤_T B. This proves both assertions. In particular a=0 realizes all c.e. degrees and a=0' forces every nonempty computable zero-density set to have complete c.e. pointed modulus. No corresponding exact Cauchy-modulus assertion is needed.

## 3. Complete index-set classification

Let I(G) consist of indices of partial computable programs which are total and output a sequence of nonempty finite subsets of G which is Følner. The Π³⁰ upper bound is Theorem 4.1 of the source (total valid output Π²⁰ plus the eventual defect conditions, with a universal computation-stage check).

For infinite computable amenable G fix g≠1. Reduce the Π³⁰-complete set P={e:∀i W_{e,i} is finite}, using a uniform array of c.e. rows. At stage s≥1 choose H_s of size N≥s with defect <1/s for the first s elements. Dovetail row entries, queue one event per step fairly and without repetitions, and on dummy steps output H_s. For an event from row i let M=ceil(N/(i+2)). Greedily choose M singleton points p such that their pairs {p,gp} are mutually disjoint and disjoint from H_s∪gH_s. Each choice excludes only finitely many points; this is effective. Let P_s be the set of chosen points and output E_s=H_s∪P_s. Every p∈P_s lies outside gE_s, hence

    ε_g(E_s)≥M/(N+M)≥1/(i+3).

For any fixed h, once among the first s elements, the union boundary bound gives

    ε_h(E_s)≤(N/s+M)/(N+M)≤1/s+1/(i+2)+1/N.

If all rows are finite, event labels tend to infinity and the output is Følner. If a row is infinite, its infinitely many queued events give a fixed positive g-defect. This is a uniform many-one reduction even to total programs; I(G) is Π³⁰-complete.

For completeness, if one also allows computable finite group presentations in the finite-domain convention, a finite nontrivial G has Følner sequences exactly those eventually constantly G. The index set is D₂(Σ²⁰)-complete: total valid output is Π²⁰ and eventual convergent outputs equal G is Σ²⁰. Given U,V∈Σ²⁰, choose a uniform c.e. row W_e finite iff e∈U and a partial computable ψ_e total iff e∉V, using the standard completeness of FIN and TOT. On nth input wait for ψ_e(n), then output a fixed proper singleton if W_e gains an entry at stage n and G otherwise. Totality holds iff e∉V and eventual G iff e∈U when total, reducing U\V. The trivial-group index set is Π²⁰-complete by totality. The index set for any nonamenable group is empty.

## 4. Scope, priority and score

The latest v2 contains both the restricted hardness theorem and the explicit generalization expectation. Searches using author/title, convergence-modulus Turing degrees and index-set completeness yielded no matching general or cone classification. Standard c.e. degree coding and the arithmetic completeness of TOT, FIN and the all-finite-row problem are credited. The proof settles this direction in the original computable discrete setting, not the separate open problems on weaker metric computability or amenability.

Internal v1.3 assessment: K=3.9 (computational structure of Følner sequences), A=4.8 (the explicit generalization direction completed and exact hierarchy, not every open direction of the paper), I=4.4 (all infinite computable amenable groups and exact modulus cones beyond the source's one-group domination theorem), D=3.9 (exact index-set classification and the cone degree realization), T=4.5 (uniform sparse-block mechanism and all effective rates). Effective A=4.704; total 4.2808/5. Candidate paper proof; no external peer review.
