# Adapted bounded-variation processes cannot almost surely avoid Brownian paths

**Source.** Gunther Leobacher and Alexander Steinicke, *Avoiding the one-dimensional Brownian graph with nearly constant functions*, [arXiv:2612.38984v1, §1.1](https://arxiv.org/html/2612.38984v1#S1.SS1), heading “No adapted processes,” conjectures that the avoiding process in Theorem 1 cannot be chosen adapted. We prove this conjecture in a stronger uniform form. The original result allowing dependence on the full Brownian path is unaffected.

**Theorem.** Let B be standard Brownian motion relative to a filtration satisfying the usual conditions, let a∈R, δ≥0 be deterministic constants, and let γ be an adapted càdlàg finite-variation process with

    |γ_0−a| + V_0^1(γ) ≤ δ  almost surely.

Then with probability at least Φ(1)^2 exp(−(|a|+δ+1)^2)>0, where Φ is the standard normal distribution function, the set {t∈[0,1]: B_t=γ_t} is uncountable. In particular no adapted process of the stipulated bounded variation can avoid Brownian motion almost surely, even with an arbitrarily large finite deterministic budget.

**Proof.** Put X=B−γ and H_t=sgn(X_{t−}) with sign zero at zero. This is bounded predictable. The continuous quadratic variation of X is t. By the occupation density formula,

    ∫_0^1 1_{X_{t−}=0} dt = 0

almost surely, since the singleton level {0} has zero Lebesgue measure. Hence ∫H²dt=1. Let L be the symmetric local time term at zero in the Tanaka formula for |X|. It is nonnegative and continuous increasing in time, carried by the zero set up to the countable jump times. In particular L_1>0 implies uncountably many actual equalities X_t=0: a nonatomic positive measure cannot be supported by a countable set.

Set K=|a|+δ+1. By the boundedness of H, Novikov's condition holds for the stochastic exponential

    Z = exp(−K∫_0^1 H_t dB_t − (K²/2) ∫_0^1 H_t²dt).

Define the equivalent probability measure Q by dQ=Z dP. Girsanov's theorem says that M=B+K∫H dt is Brownian under Q. The process M'=∫H dM is also Brownian under Q by its quadratic variation t and Lévy's characterization. Equivalence preserves all the almost sure assertions above.

Tanaka's formula, with the jump correction combined with the jumps of the finite-variation term, gives

    |X_1| = |X_0| + M'_1 − K∫H²dt + L_1 + A,

where A consists of the continuous finite-variation integral and the increments |X_t|−|X_{t−}| at jumps. Because absolute value is 1-Lipschitz, |A|≤V_0^1(γ). Moreover |X_0|=|γ_0|≤|a|+|γ_0−a|.

On the measurable event L_1=0 we conclude

    0 ≤ |X_1| ≤ |a|+δ+M'_1−K = M'_1−1,

so M'_1≥1. Therefore Q(L_1>0)≥Φ(1). The same exponential martingale estimate with coefficient 2K yields E_P Z²≤exp(K²), because H²≤1. Cauchy–Schwarz now implies

    Φ(1) ≤ Q(L_1>0) ≤ (E_P Z²)^(1/2) P(L_1>0)^(1/2),

giving the claimed lower bound. Since the local time measure is nonatomic and supported on the left/right zeros (which differ only at countably many jumps), the positive measurable event L_1>0 forces uncountably many actual intersections. ∎

## Connection with the source's finite-jump convention

The original Theorem 1 permits pure-jump functions with finitely many jumps, without explicitly requiring right-continuity at the finitely many exceptional jump points. Under the usual right-continuous filtration an adapted piecewise-constant finite-jump process can be replaced, for t<1, by its right limits, preserving the given terminal value. This is adapted (use F_{t+}=F_t), càdlàg, and differs only at finitely many times. The augmented bound |γ_0−a|+V cannot increase, by taking right limits in finite partitions and using the triangle inequality at zero. If the original process had no intersections almost surely, its càdlàg modification would have at most finitely many, contradicting the theorem. This covers the conjecture as stated for the finite-jump candidate functions, not merely a smoother special case.

## Prior literature

The source v1 dated 23 Dec 2026 explicitly conjectures the adapted obstruction in §1.1 and gives a more special Girsanov example for quadratic covariation drift. We credit the standard Tanaka, occupation density, Girsanov and Lévy characterizations (e.g. Revuz–Yor, Chapters VI and VIII). Earlier deterministic-function intersection results and deterministic impermeable-graph examples are not this uniform adapted-process theorem. The actual WRS paper/answer collections, TruReTuring, Transoperability, Omega, IIS and Luminary queries for the arXiv ID, title, authors and adapted Brownian graph avoidance, as well as ordinary and AIxIV/Hexagon/GitHub searches, found no matching directly stated previous answer in the bounded audit. Candidate proof pending external review.
