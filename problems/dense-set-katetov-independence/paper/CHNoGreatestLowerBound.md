# Under CH, no greatest lower bound for the countable-ordinal critical ideals

**Conditional candidate paper result, not counted as a full unconditional solution.** This addresses Hu–Luo [Question 7.2](https://arxiv.org/html/2608.02686v1#S7) and the same earlier question of Kowalczuk [Questions 3.4 and 3.7](https://arxiv.org/pdf/2603.00674v1#page=7). We prove that CH implies nonexistence of a greatest lower bound in the entire Katětov order of ideals on countably infinite sets, not just in the collection of coordinate-ideal candidates. We do not establish the opposite consistency direction or an unconditional ZFC nonexistence theorem.

## General theorem

Assume CH. Let (J_α:α<ω₁) be any strictly decreasing chain of proper ideals containing the finite subsets of their respective countably infinite underlying sets, in the Katětov order. Then it has no greatest lower bound.

We use the convention I≤_K J if there is a map from the domain of J to that of I whose inverse images of I-small sets are J-small.

### A countable almost-disjoint realization of an infimum

Let R_n⊆ω be an at most countable nonempty family of infinite sets with pairwise finite intersections. Suppose h_n is a bijection from the domain of J_n onto R_n. Put

$$I_{\mathcal R}=\{B\subseteq\omega:\ h_n^{-1}[B]\in J_n\text{ for every }n\}.$$

This is a proper ideal and I_R≤_K J_n, witnessed by h_n. Moreover it is their greatest lower bound. Let K be any lower bound and let f_n be maps witnessing K≤_K J_n. Enumerate the charts R_n by a finite or initial ω-index sequence, and define R'_n=R_n\setminus⋃_{i<n}R_i. The R'_n are pairwise disjoint and R_n\R'_n is finite. Define f on R'_n to be f_n∘h_n^{-1}, and give f an arbitrary fixed value outside their union. For B∈K, h_n^{-1}[f^{-1}[B]] is contained in f_n^{-1}[B] together with finitely many points (since h_n is injective). It belongs to J_n. Hence f witnesses K≤_K I_R.

### Diagonal construction

Suppose J is a lower bound of the whole chain. Transfer its underlying set to ω by a bijection. We construct another lower bound I with I not ≤_K J, showing that J cannot be greatest.

By CH enumerate all maps ω→ω as (g_ξ:ξ<ω₁). Start with one infinite chart R_* with infinite complement, and a bijection h_* from the domain of J_0 to R_*.

At each stage ξ<ω₁ we add an infinite chart R_ξ, a bijection h_ξ from the domain of J_ξ onto R_ξ, and a test set A_ξ⊆ω. Require:
- the charts are pairwise almost disjoint;
- A_ξ belongs to the ideal determined by all previously added charts;
- g_ξ^{-1}[A_ξ] is not in J;
- each chart added at stage ξ or later meets A_ξ only finitely;
- the complements of all charts and test sets already added have the strong finite intersection property (every finite intersection infinite).

All previously added charts and test sets form a countable family at any stage ξ. In particular the ideal I_ξ obtained from the old charts is the greatest lower bound of the corresponding countable subfamily of chain ideals by the preceding argument. Choose ordinals γ,β with all previous chain indices less than γ<β<ω₁. Then J_γ≤_K I_ξ because J_γ is a lower bound of the old ideals. Were I_ξ≤_K J, we would get

$$J_\gamma\le_K I_\xi\le_K J\le_K J_\beta,$$

contradicting strict decrease. Thus g_ξ does not witness I_ξ≤_K J. Choose B∈I_ξ with g_ξ^{-1}[B]∉J.

Take an infinite pseudointersection P of the countable old family of complements. Its existence follows by the elementary diagonal argument: enumerate the constraints, then choose a fresh point in the first n constraints at step n. Partition P into two infinite sets P_0,P_1. At least one of B∩P_0 and B\P_0 has J-positive inverse image under g_ξ, since their union is B and J is an ideal. Choose that part as A_ξ. If A_ξ=B∩P_0, retain P_1; otherwise retain P_0. The retained set is infinite, disjoint from A_ξ, and is still a pseudointersection of all old complements. Divide it into two infinite subsets. Take one as the new chart R_ξ, and retain the other as evidence that the strong finite intersection property survives adjoining the two new complements. Choose any bijection h_ξ as required. This chart is almost disjoint from every old chart and every old test set, and disjoint from A_ξ. The other desired properties follow by heredity of I_ξ and choice of A_ξ. At limit stages each finite subfamily already appears at a previous stage, so the invariant persists.

Finally define

$$I=\{B\subseteq\omega:\ h_*^{-1}[B]\in J_0\text{ and }h_\xi^{-1}[B]\in J_\xi\text{ for all }\xi<\omega_1\}.$$

It is a proper ideal (already the first chart prevents ω from belonging to it) containing the finite sets, and every h_ξ witnesses I≤_K J_ξ. For each ξ, A_ξ is small on every earlier chart since A_ξ∈I_ξ; its intersections with its own and all later charts are finite. Thus A_ξ∈I. But g_ξ^{-1}[A_ξ]∉J, so every possible witness g_ξ fails. Hence I not ≤_K J, proving the theorem.

## Application and scope

For the countable-ordinal critical ideals conv_α, 2≤α<ω₁, the strict inequalities conv_β≤_K conv_α and conv_α not ≤_K conv_β for α<β are established by Filipów–Kowalczuk–Kwela ([Critical ideals for compact spaces](https://arxiv.org/abs/2503.12571)), explicitly quoted in Kowalczuk [Proposition 2.4](https://arxiv.org/pdf/2603.00674v1#page=4). The theorem therefore applies to this cofinal chain. Under CH there is no greatest lower bound at all. In particular the special candidate conv_{ω₁} from Kowalczuk Question 3.7 cannot be one in CH models either.

This is stronger than merely separating two choices of dense set in the product, since the diagonal argument defeats any proper ideal proposed as a greatest lower bound, without any definability assumption. It uses CH to enumerate all real-coded maps while maintaining only countably many past constraints at each stage. We do not claim that removing CH is straightforward. The MA result for Hu–Luo Q7.1 identifies all dense-set variants, but it does not by itself imply that any of them dominates every arbitrary lower bound. Thus the general existence/independence classification is still open here.

The strict chain and countable infimum techniques are credited to the cited sources; the almost-disjoint chart recursion is the new conditional argument. Actual WRS paper/answer indexes and public source/title and GLB searches did not locate a direct prior account. This is a candidate result pending external review, not a globally certified priority or full unconditional answer.
