# Zero-density splitting and the dual of classical reaping; biased null-ideal reductions

**Status:** Independent short proof and relational-system supplement to already answered Questions E and F of Farkas–Klausner–Lischka, *More on halfway new cardinal characteristics*, JSL 90 (2025), 1324–1339, [arXiv:2304.09698, Section 5](https://arxiv.org/pdf/2304.09698#page=13), [journal DOI](https://doi.org/10.1017/jsl.2023.62). No Lean or external referee verification. The two independently numbered questions are distinguished below.

We show in ZFC
$$
\mathrm{Cov}(\mathcal N)\le_T\mathrm{Reap}_{\rho}
\quad(0\le \rho\le1),\qquad
\mathrm{Reap}^{\perp}\le_T\mathrm{Reap}_0.
$$
The second result implies the inequalities in the **opposite** directions from the proposed lower/upper bounds in Question F:
$$
\mathfrak s_0\le\mathfrak r,\qquad
\mathfrak s\le\mathfrak r_0.
$$
In the classical Blass–Shelah model of \(\mathfrak r<\mathfrak s\) this answers every alternative in Question F negatively, simultaneously:
$$
\mathfrak s_0=\aleph_1<\mathfrak s=\mathfrak d=\aleph_2,
\qquad
\mathfrak b=\mathfrak r=\aleph_1<\mathfrak r_0=\aleph_2.
$$
No new forcing construction or large-cardinal hypothesis is needed.

## 1. Conventions

For infinite R⊆omega and S⊆omega, write S|_rho R if the ratio |S∩R∩n|/|R∩n| converges to rho as n→infty (ignore indices at which the denominator is zero). At endpoints insist S is infinite coinfinite, as in the source. For all rho define the reaping relational system with the **negation** of rho-splitting as its relation: this is the convention consistent with the paper's definitions in Section 2, its intended numerical invariants in Section 5, and the duality used in Fact 5.4. Write Reap for the corresponding ordinary (not density) nonsplitting relation. Its dual has input R, output S, and relation "S splits R." Thus b(Reap)=s, d(Reap)=r, b(Reap^perp)=r, d(Reap^perp)=s. The endpoint system has b=s_0, d=r_0.

For systems A=(X,R,Y), B=(X',R',Y'), a Tukey map consists of F:X→X', G:Y'→Y with F(x) R' y' implying x R G(y'). Then b(B)≤b(A), d(A)≤d(B).

## 2. Question E: the null-ideal comparison for every parameter

The source's fair-coin proof for rho=1/2 can be transferred to arbitrary biased independent coordinates using a measurable map of the fair-coin space.

Partition omega into countably many pairwise disjoint infinite sets J_n; enumerate each J_n in increasing order. From x∈2^omega form U_n(x)∈[0,1] by regarding the bits of x on J_n as a binary expansion. Under fair product measure, the U_n are independent uniform random variables on [0,1]. Set
$$
p_n=\begin{cases}
\rho&0<\rho<1,\\
1/(n+2)&\rho=0,\\
1-1/(n+2)&\rho=1.
\end{cases}
$$
Let S(x)={n:U_n(x)<p_n}. Since both sums of p_n and 1-p_n diverge, independence and Borel–Cantelli imply S(x) is infinite coinfinite almost surely. Redefine S(x) to a fixed infinite coinfinite set on the Borel exceptional null set. The resulting map F_rho is Borel on the whole space.

Fix any infinite R={r_0<r_1<...}. The indicators of r_j∈S(x) are independent Bernoulli variables of means p_(r_j); their sample averages converge almost surely to rho. For completeness, for k=m^2 the variance of the centered sum of the first k variables is at most k, so Chebyshev's inequality gives probability at most 1/(epsilon^2 m^2) of centered average exceeding epsilon in absolute value. Summation and Borel–Cantelli for each positive rational epsilon give convergence along the squares. Since the variables and their means are bounded by one and consecutive squares have relative gap tending to zero, the same convergence holds at all k. The mean averages converge to rho by Cesàro convergence. The ratio over R∩n is exactly one of those averages, whose index tends to infinity. Modification on the fixed exceptional null set does not change the almost-sure result.

Define the Borel null set
$$
D_\rho(R)=\{x:F_\rho(x)\text{ does not rho-split }R\}.
$$
The set is Borel uniformly in R: the convergence-to-rho condition is a countable combination of the finite-count inequalities, and F_rho is Borel. It is null by the preceding argument. For all x,R the implication required for the Tukey connection is immediate:
$$
F_\rho(x)\ \mathrm{Reap}_\rho\ R\ \Longrightarrow\ x\in D_\rho(R).
$$
Thus F_rho and R↦D_rho(R) are the desired maps from Cov(N)=(2^omega,in,N). This proves exactly the stronger alternative in Question E. In particular s_rho≤non(N) and cov(N)≤r_rho for every interior rho and, additionally, the endpoint rho=0,1. No identification of fair and biased null ideals on the *same* coordinates was assumed; the explicit independent-block transformation is essential.

## 3. Question F: reverse classical comparison via sparse subsequences

For each R={r_0<r_1<...} let
$$
T(R)=\{r_{j^2}:j\ge1\}.
$$
This is infinite coinfinite and has density zero relative to R. The map T on [omega]^omega is Borel (membership is determined by the finite rank of a given integer in R).

**Key implication.** If X is infinite and does not ordinarily split R, then T(R) has relative density zero in X.

Indeed, there are two cases. If R∩X is finite, then T(R)∩X is finite, giving the conclusion. Otherwise the nonsplitting assumption says R\X is finite, of size c say. For sufficiently large n write k=|R∩n|. We have |T(R)∩X∩n|≤sqrt(k)+1 and |X∩n|≥k-c. Hence
$$
0\le\frac{|T(R)\cap X\cap n|}{|X\cap n|}
\le \frac{\sqrt{k}+1}{k-c}\longrightarrow0.
$$
Notice the direction of the ordinary splitting relation: it is X that does not split R, not vice versa. This is why the dual classical reaping system appears.

Taking contrapositives, if T(R) does **not** 0-split X, then X ordinarily splits R. Thus the maps F(R)=T(R) and G(X)=X give the Borel Tukey connection
$$
\mathrm{Reap}^{\perp}\le_T\mathrm{Reap}_0.
$$
Bounding and dominating inequalities give s_0≤r and s≤r_0. Alternatively, for the first inequality simply thin every member of an ordinary reaping family to a relative-density-zero infinite subset. For the second, if a family of targets has size less than s, take a real unsplit by the union of all finite equal-density partitions of those targets. With respect to each R and each k, the real is either almost disjoint from R or almost contained in one of k residue classes of the enumeration of R; the relative upper density is at most 1/k for every k. This is a 0-splitter of all targets.

Combining with the source's Fact 5.4 and the endpoint consequence of Section 2 gives the ZFC bounds
$$
\operatorname{cov}(\mathcal M)\le \mathfrak s_0
\le\min(\mathfrak d,\mathfrak r,\operatorname{non}(\mathcal N)),
\qquad
\max(\mathfrak b,\mathfrak s,\operatorname{cov}(\mathcal N))
\le\mathfrak r_0\le\operatorname{non}(\mathcal M).
$$
The two category bounds here are already stated in the source.

### Simultaneous strict separation

Use the classical model of Blass–Shelah in [*There may be simple P-points...*, APAL 33 (1987), Section 5](https://shelah.logic.at/files/95868/242.pdf) in which an ultrafilter has a base of size aleph_1 and s=d=c=aleph_2, b=aleph_1. The source of our problem itself cites this consistency example before Question C. Since a base of a nonprincipal ultrafilter is an ordinary reaping family, r=aleph_1.

The two proved inequalities imply s_0≤aleph_1 and r_0≥aleph_2. No countable family of infinite sets is 0-splitting: given (S_j:j<omega), build an infinite R in successive finite blocks, taking each block entirely from the next S_j in a schedule repeating every j infinitely often, using fresh points above the previous block and block size larger than k times the existing total at stage k. At endpoints of the blocks corresponding to j, the ratio of the number of points in R∩S_j exceeds 1-1/(k+1), so S_j cannot 0-split R. Hence s_0≥aleph_1. The trivial r_0≤c holds because for each infinite coinfinite S the target R=S is not 0-split by S. Consequently the two endpoint values are exactly aleph_1 and aleph_2 in the same model.

It follows that all four proposed universal cardinal assertions in Question F, namely d=s_0, b=r_0, s_0≥s, and r_0≤r, fail consistently, already simultaneously. In particular the proposed Tukey equivalence Dom^perp≡Reap_0 cannot hold in ZFC. Under CH all the stated cardinals equal aleph_1, so the numerical identities themselves are consistent also; we make no claim that the Tukey equivalence follows from CH.

## 4. Additional general preservation observation

The separation s_0<d does not depend on the Blass–Shelah construction: any forcing with the Laver property preserves the 0-splitting family of all ground-model infinite coinfinite subsets of omega. Here is a direct argument. Partition omega in the ground model into successive finite blocks I_k of sizes strictly exceeding 2^k(k+1)^2+1. For a name of an infinite target R, the finite-valued name R∩I_k is localized eventually by a ground slalom of at most 2^k possible patterns per block (the Laver property). In I_k exclude from consideration the first (k+1)^2 members of each candidate pattern, or the entire pattern if it is smaller. The total number excluded is at most 2^k(k+1)^2. Pick one ground point t_k outside the excluded union. The set S={t_k:k<omega} is infinite coinfinite. Eventually whenever t_k∈R, the actual pattern is localized, so R already has at least (k+1)^2 points in I_k below t_k. At that hit the numerator is at most k+1. The ratios tend to zero at hit positions, and between successive hits the numerator stays constant while the denominator is nondecreasing. If there are finitely many hits the conclusion is automatic. Thus S 0-splits R.

In particular the standard countable-support omega_2-stage Mathias iteration over CH has s_0=aleph_1 while s=d=aleph_2, because Mathias forcing is proper with the Laver property, which is preserved by countable-support iterations. This is a supplementary model, not necessary for Section 3. For the classical properties of this iteration see Khomskii's [lecture notes on forcing, Section 6](https://www.math.uni-hamburg.de/home/khomskii/ST2013/bogotalecture.pdf#page=40) and the Laver property definition in the source preceding Lemma 3.3.

## 5. Scope and priority

**Priority correction (30 December 2026):** David Valderrama, [*Splitting Families, Reaping Families, and Families of Permutations Associated with Asymptotic Density*, arXiv:2506.21059, Corollaries 2.5 and 2.7](https://arxiv.org/pdf/2506.21059#page=3), already explicitly answers Questions E and F (and proves the stronger exact identities s_0=cov(M), r_0=non(M)). His argument uses Brech–Brendle–Telles [*Density cardinals*, arXiv:2410.21102, Theorems 16 and 18](https://arxiv.org/pdf/2410.21102#page=8) and order-preserving permutations. Here we give independent direct elementary Borel maps via Bernoulli products and sparse subsequences. These may be retained as alternate proofs/supplements, not as new solutions or priority claims. Both original numbered questions are excluded from the new-result count. The classical forcing model is fully credited, and the new arguments are the explicit maps in Sections 2–3. We do not claim to solve the distinct open problem whether s_rho is independent of every interior rho (Question D), nor the consistency questions A and C about the exact bisecting invariants.
