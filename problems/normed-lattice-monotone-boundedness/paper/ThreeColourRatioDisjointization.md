# Disjoint finite-join bounds imply monotone boundedness

Candidate affirmative answer, in fact without the demicontinuity assumption, to Eugene Bilokopytov, [*Variants of order semicontinuity in Banach lattices*, arXiv:2609.03070v1, Question 5.6](https://arxiv.org/pdf/2609.03070v1#page=18).

**Theorem.** Let F be a normed lattice with unit ball B_F. Suppose every disjoint D⊆F₊ whose finite joins D^∨ are in B_F is order bounded in F. Then F is monotonically bounded.

By the source Theorem 5.1(iii)⇒(i), it suffices to prove that every upward directed dominable P⊆B_F∩F₊ has an upper bound in F. Set E=F^u, the universal completion, and f=sup_E P (for empty P or f=0 the conclusion is immediate). F is an order-dense sublattice of E. We use band projections in E only as proof tools, not as operations required to exist in F.

## 1. A maximal disjoint family of local witnesses

Since sup P=f, sup_{p∈P}(2p−f)^+=f. Choose by Zorn's lemma a maximal pairwise disjoint family of nonzero u_i∈F₊ such that for each i some p_i∈P satisfies u_i≤(2p_i−f)^+. Write Π_i for the band projection in E onto the principal band of u_i.

The bands of u_i cover the band of f. Indeed, if some nonzero w≤f were disjoint from all u_i, then w∧sup_{p∈P}(2p−f)^+=w>0. Meet with w preserves this positive supremum, so for some p the meet w∧(2p−f)^+ is nonzero. Order density of F supplies a nonzero u∈F₊ below it, disjoint from all u_i, contradicting maximality. Also u_i belongs to the band of (2p_i−f)^+, which is disjoint from (2p_i−f)^−; hence 2Π_i p_i≥Π_i f.

## 2. Three-colour proportional masks

For each i and integer n define in F

d_{i,n}=p_i ∧ 2(p_i−2^{n−1}u_i)^+ ∧ (2^{n+2}u_i−p_i)^+.

These are positive, d_{i,n}≤p_i and d_{i,n}≤2^{n+2}u_i. If n′≥n+3, the last factor in d_{i,n} and the second in d_{i,n′} are dominated by positive and negative parts of the same difference p_i−2^{n+2}u_i (up to a positive scalar), hence disjoint. Across distinct i the masks are disjoint because they lie in disjoint bands. It follows that each of three families D_c={d_{i,n}:n≡c mod 3, i arbitrary} (discard zero if desired) is disjoint.

We claim sup_n d_{i,n}=Π_i p_i in E. Suppress i and write p,u. For each integer k let Q_k be the band projection onto the band of (p−2^k u)^+. These projections decrease with k. On the range of Q_k−Q_{k+1}, one has 2^k u≤p≤2^{k+1}u after projection, and the displayed formula gives d_k=p there. On the complementary band I−Q_m, p≤2^m u; on Q_{M+1}, p≥2^{M+1}u, so 2(p−2^M u)^+≥p there. The finite band partition for m≤M therefore gives

p ≤ (∨_{n=m}^M d_n) + 2^m u + 2(p−2^M u)^+.

Apply Π_u, let m tend to −∞ using the Archimedean property, then let M tend to +∞. The last term after projection decreases to zero by the principal band projection formula Π_u p=sup_{k≥1}(p∧ku). Thus Π_u p≤sup_n d_n. Conversely every d_n≤p lies in the band of u, so d_n≤Π_u p. This proves the claim.

## 3. Domination of the original directed set

Each finite join of D_c is at most the join of its finitely many associated p_i's, which in turn is at most a single member of P by upward directedness. By lattice monotonicity of the norm, every finite join lies in B_F. The hypothesis supplies g_c∈F₊ bounding D_c. Let g=∨_{c=0,1,2}g_c. For every i, g≥sup_n d_{i,n}=Π_i p_i, hence 2Π_i g≥Π_i f. Since the bands of the u_i cover the band of f, the common positive part (f−2g)^+ must vanish. Therefore f≤2g, giving an upper bound in F for P. The source Theorem 5.1 proves monotone boundedness. ∎

The argument does not require demicontinuity, norm completeness, or the source's supplementary SMP assumption. It is a three-colour ratio disjointization using only finite lattice operations in F, in contrast to assuming available band projections in F. The classical universal-completion and principal-band projection facts are used only inside E. A related topological cozero-layer construction appeared in a [2022 MathOverflow answer](https://mathoverflow.net/questions/418944/can-a-point-of-a-compact-set-be-approximated-by-a-disjoint-union/418952); it does not give this vector-lattice result.

**Audit:** original v1 Question 5.6 and Theorem 5.1 verified; the actual WRS catalogs found unrelated results by the author but no match to this question/source, actual TruReTuring and repository ledgers likewise no match. Independent open catalog Q4201 and EmergentMind list the question as open. Candidate paper proof awaiting external review; not Lean verified.
