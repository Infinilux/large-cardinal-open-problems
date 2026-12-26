# Liminal burning: path asymptotics and the near-linear menu regime

**Status:** partial answers to the open directions of Bonato et al. Full exact path values for all k, and exact complexity for k near N/log N, remain unresolved. Proofs below independently checked. No new Lean formalization.

Source: Anthony Bonato, Trent G. Marbach, John Marcoux and Teddy Mishura, *Between burning and cooling: liminal burning on graphs*, arXiv:2505.10727 and Discrete Mathematics 349 (2026), 115198, https://doi.org/10.1016/j.disc.2026.115198, §6 (future directions). The persistent eligibility convention is that after propagation the Saboteur reveals up to k fresh unburned vertices, and the Arsonist may ignite an unburned revealed vertex, including one revealed in an earlier round. The game terminates when all vertices burn. The argument explicitly indicating the use of persistent eligibility is not asserted for a fresh-menu-only alternate interpretation. The fixed-k hypercube question and the consecutive-parameter gap question have existing public work; we do not duplicate them.

## 1. A uniform bound on connected graphs and the path leading constant

For every finite connected G on N vertices under persistent eligibility,

b_k(G) ≤ ceil((N+1)/(k+1))+b(G).

In particular for the N-vertex path,

ceil((N+1)/(k+1)) ≤ b_k(P_N) ≤ ceil((N+1)/(k+1))+ceil(sqrt(N)).

Thus b_k(P_N)~N/(k+1) as N→∞ for fixed k, and more generally whenever k=o(sqrt(N)). This identifies the leading coefficient, not only linear growth.

Proof of upper bound. Let U be the set of unburned unrevealed vertices (after each stage). A reveal step removes k members or all that remain. If after a reveal step U is nonempty, its complement is nonempty and connectivity gives an edge uv with u∈U and v∉U. If v is already burned, u burns at the next propagation. Otherwise v is revealed and unburned, so choose v as this round's ignition; again u burns at the next propagation. In either case at least one extra U-vertex disappears before the next reveal step as long as U has not yet been exhausted. It follows by induction that after t reveal rounds |U|≤max(0,N−kt−(t−1)) until exhaustion; when U becomes empty it stays empty. Therefore after at most ceil((N+1)/(k+1)) rounds every vertex is burned or revealed. From then on the Arsonist can follow an ordinary optimal burning schedule, taking at most b(G) more rounds (existing burned vertices only help).

For the lower bound on a path with vertices 1,...,N, the Saboteur reveals the k leftmost unburned unrevealed vertices at each step, or all when fewer remain. The set B∪R of burned or revealed vertices is always an initial path prefix. The first reveal gives a prefix of size at most k. Each later propagation enlarges this prefix by at most one because the path has only one right boundary edge; the reveal enlarges it by at most k. Ignition of a revealed vertex cannot enlarge B∪R. After t completed rounds the prefix has size at most (k+1)t−1. To burn every vertex requires N≤(k+1)t−1. This proves the lower bound and the asymptotic conclusion using the classical exact b(P_N)=ceil(sqrt(N)).

Ambrose et al., arXiv:2509.20572v2, Theorem 3.1, gives the exact capacity-two path value; we do not claim that as new. The general exact capacity-k path problem is not closed by the displayed bounds.

## 2. Near-linear reveal capacity: a coNP-hardness result

We prove that the decision problem asking whether b_k(G)≥c with k=f(N)=ceil(N/log_2 N) (N the input graph order) is coNP-hard, including the subpolynomial separation regime left open in §6. This is for general finite graphs, not a connected-only promise.

### Padding lemma

If G has s vertices and s≤k≤m, then

b_k(G ⊔ K_m)=1+b(G).

This extends the complete-graph padding observation of the source's Theorem 31 from a clique of size exactly k to every clique of size at least k.

The Saboteur can reveal only clique vertices in round 1; the first ignition must be used there. At round 2 the whole clique is burned by propagation, and all of G can be revealed because s≤k. The remaining G cannot burn faster than its ordinary burning number. Thus b_k≥1+b(G).

Conversely if round 1 reveals any clique vertex, ignite it; the clique is completely burned at the next propagation, and every remaining unrevealed vertex of G can then be revealed. Follow a standard optimum burning schedule on G for the upper bound. If instead round 1 has no clique vertex, all vertices of G must have been revealed (since the rule requires k fresh vertices unless fewer exist overall). Ignite the first source of an optimal G-burning schedule. Round 2 must reveal a clique vertex, since all of G was already revealed; ignite one then. At round 3 the clique is entirely burned. Shift the remaining ordinary optimal schedule for G by one round; existing propagation cannot delay any planned completion. This gives a total of at most 1+b(G).

### Reduction

Given an instance (G,c) of ordinary Burning on s vertices with decision b(G)≤c, take N=s², m=N−s. For all sufficiently large s, s≤ceil(N/log_2 N)≤m; the finitely small sizes can be answered directly. Construct H=G⊔K_m, of size polynomial in s, so its prescribed reveal parameter is k=ceil(N/log_2 N). The padding lemma yields b_k(H)=1+b(G). Thus the complement decision b(G)≥c+1 is equivalent to b_k(H)≥c+2. As ordinary Burning is NP-complete, the target is coNP-hard. The same existence-of-padding reasoning applies to fixed floor/ceil conventions or another fixed log base with eventual s≤f(s²)≤s²−s. It does not establish PSPACE-completeness or an exact complexity class for this regime.

## 3. A logarithmic-alternation upper bound in the same regime

Each reveal round removes k fresh eligible vertices or all that remain; propagation can only accelerate this exhaustion. Therefore there are at most ceil(N/k) rounds with a nonempty new reveal. After all fresh vertices are exhausted the Saboteur has no further strategic choice, and the Arsonist acts on revealed vertices with ordinary propagation.

To decide b_k(G)≥c, use an alternating polynomial-time machine to quantify a legal Saboteur menu existentially and all legal Arsonist replies universally at each such reveal round (terminating the game when complete); all board updates take polynomial time. After the fresh vertices are exhausted, universally guess the remaining legal Arsonist choices and check the horizon deterministically, in one universal block. With k=ceil(N/log_2 N), the number of reveal rounds is O(log N); the alternating algorithm therefore uses O(log N) alternations, beyond the coNP-hard lower bound but not a matching complete characterization.

We leave exact path values and matching complexity bounds to further work.
