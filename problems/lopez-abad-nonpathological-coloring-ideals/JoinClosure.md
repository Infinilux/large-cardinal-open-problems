# Non-pathological ideals are closed under square sums and countable joins

**Status (31 December 2026):** complete candidate ZFC paper proof answering López-Abad–Olmos-Prieto–Uzcátegui-Aylwin, *Fσ-ideals, colorings, and representation in Banach spaces*, [arXiv:2501.15643, Question 5.27, p. 30, and Question 5.32, p. 31](https://arxiv.org/pdf/2501.15643#page=30). It also settles the source's unnumbered question on Q-coloring ideals immediately before Proposition 5.31 (and the d=2 instance of Question 5.37). Every countable join of B-ideals is B-representable. For finite joins there is a quantitative common-measure envelope estimate, which additionally proves closure of non-pathological analytic P-ideals (C-ideals) under finite joins.

We use the source's notation A⊔B={a∪b:a∈A,b∈B} on the **same** domain ω (Preliminaries, p. 4). For ideals this is their join, closed under subsets and finite unions. Some joins may be all of P(ω). The representations below are valid even for that improper family, by a possibly bounded non-pathological submeasure; if one's convention reserves “ideal” for proper families, the conclusions assert that every proper such join remains in the indicated class. No general properness of arbitrary joins is claimed.

## 1. Main finite measure-envelope theorem

Let r≥1 be finite and let φ₁,…,φ_r be arbitrary non-pathological lower semicontinuous submeasures on ω, finite on singleton sets. Use the standard definition that a non-pathological submeasure is the supremum of nonnegative countably additive measures which it dominates (source Preliminaries p. 4). One may take just finitely supported dominated measures for computing the supremum: restrictions preserve domination and measure values are obtained as increasing limits on finite subsets.

Define the common-measure envelope

\[
 \rho(A)=\sup\{\mu(A):\mu\text{ is a nonnegative finite-support measure},
                       \quad \mu\le\phi_i\text{ for every }1\le i\le r\}.
\tag{1}
\]

This is a non-pathological lsc submeasure, as a supremum of continuous additive measures; its singleton values are bounded by those of each φ_i.

Define the partition cost
\[
 \tau(A)=\inf\left\{\sum_{i=1}^r\phi_i(A_i):
                                  A=\bigsqcup_{i=1}^r A_i\right\}.
\]
Then

\[
                         \boxed{\rho(A)\le\tau(A)\le r\rho(A)}
\tag{2}
\]
for every A⊆ω, in the extended nonnegative reals. In particular,

\[
 \operatorname{Fin}(\rho)=
                 \operatorname{Fin}(\phi_1)\sqcup\cdots\sqcup
                                      \operatorname{Fin}(\phi_r).
\tag{3}
\]

The first inequality in (2) is clear because for any partition and any common dominated measure μ, additivity gives μ(A)=∑μ(A_i)≤∑φ_i(A_i).

For the other inequality, first let F be finite. For each i define the admissible finite-dimensional measure polytope

\[
 P_i(F)=\left\{u\in[0,\infty)^F:
                   \sum_{v\in S}u(v)\le\phi_i(S)\quad\forall S\subseteq F\right\}.
\]

It is compact convex: the finitely many linear inequalities are closed, and every coordinate is at most the finite value φ_i({v}). It is nonempty since it contains zero. Each such vector, extended by zero outside F, represents a globally dominated measure (use monotonicity of φ_i and test the intersection with F). Conversely restrictions to F of dominated measures are precisely these vectors. Non-pathology of φ_i implies, for every S⊆F,
\[
                       \phi_i(S)=\max_{u\in P_i(F)}\sum_{v\in S}u(v).
\tag{4}
\]

Relax the partition of F by allowing arbitrary fractional weights w_i(v)≥0 with Σ_i w_i(v)=1 at each vertex v. Let W be this finite product of simplices. The objective is
\[
 L(w,u_1,\ldots,u_r)=\sum_{i=1}^r\sum_{v\in F} w_i(v)u_i(v).
\]
It is bilinear and continuous on the two nonempty compact convex sets W and ∏_i P_i(F). Finite-dimensional minimax gives
\[
 \begin{aligned}
 \min_{w\in W}\max_{u_i\in P_i(F)}L(w,u_1,\ldots,u_r)
 &=\max_{u_i\in P_i(F)}\min_{w\in W}L(w,u_1,\ldots,u_r)\\
 &=\max_{u_i\in P_i(F)}\sum_{v\in F}\min_i u_i(v)\\
 &=\rho(F).
 \end{aligned}
\tag{5}
\]
The middle equality follows by minimizing independently at each v. For the last equality, the coordinate minimum u(v)=min_i u_i(v) is dominated by every φ_i, since it is pointwise ≤u_i and thus satisfies each family's finite subset inequalities. In the reverse direction any common dominated finite-support measure restricted to F belongs to every P_i(F); take all u_i equal to that vector. This proves equality with (1), and extrema exist by compactness. Measures supported off F do not affect ρ(F), since restricting them to F retains admissibility.

Choose an optimal fractional allocation w in (5), and put each vertex v into one part F_i on which w_i(v) is maximal, resolving ties in any fixed way. On that part w_i(v)≥1/r. By (4),

\[
 \phi_i(F_i)\le r\max_{u_i\in P_i(F)}\sum_{v\in F}w_i(v)u_i(v).
\]

The separate maxima may be summed because the u_i range independently over their polytopes. Equation (5) therefore yields a genuine partition with
\[
                             \sum_i\phi_i(F_i)\le r\rho(F).
\tag{6}
\]
This proves (2) on finite sets (the empty set has all costs zero).

Now let A be arbitrary with ρ(A)=M<∞. In the compact space of all assignments of A to r labeled parts impose, for each finite F⊆A, the constraint that the resulting pieces of F have total cost at most rM. Each constraint is clopen because it depends only on finitely many assignments. Any finite list of constraints is satisfiable by (6) on the union of the corresponding finite sets; monotonicity of the φ_i ensures its restrictions satisfy the separate constraints. Extend that assignment arbitrarily off the finite union. Compactness provides a single partition of A satisfying all constraints. Taking increasing finite initial segments of A and using lower semicontinuity of the φ_i then gives total cost ≤rM. If ρ(A)=∞, the upper inequality in (2) is vacuous and its lower inequality forces τ(A)=∞. This establishes (2) in full and proves (3) (a finite cover by ideal members can always be made a disjoint partition by removing repeated elements).

Thus finite joins of non-pathological Fσ families are represented by the single explicit non-pathological envelope (1), with no assumption that the original representations use special measures, supports or Banach bases.

By the equivalence with B-representability recalled in the source §2 (attributed there to Martínez et al.), (3) answers Q5.27 affirmatively, indeed for every finite number of B-ideals. Alternatively, define coordinate vectors x_n=(μ({n})) indexed by the common dominated finite measures in (1). They are bounded in the supremum norm, so their closed linear span in the corresponding ℓ∞ is a separable Banach space; for finite F the norm of their sum is exactly ρ(F), giving a direct B-representation of Fin(ρ).

## 2. Countable joins

The finite result also yields a convenient countable extension. Let \(I_i=\operatorname{Fin}(\phi_i)\) (1≤i<ω) be any sequence of non-pathological Fσ families. Let ρ_n be the common-measure envelope of the first n submeasures, so ρ_n is decreasing in n and Fin(ρ_n) is the join of the first n ideals by (3).

Put
\[
                         \Psi(A)=\sup_{n\ge1}\min(\rho_n(A),n).
\tag{7}
\]

Each capped expression min(ρ_n,n) is non-pathological, since it is the supremum of the common dominated finite-support measures in (1) with the additional condition that their total mass is ≤n. Indeed, given a measure approximating the value on A, restrict it first to A (retaining finite support and domination) and, if necessary, scale it down to have total mass n. This obtains the capped value in the supremum, including the case of an infinite original value. The reverse inequality for that supremum is immediate. Hence (7) is a supremum of finite-support measures, and is lsc and non-pathological. Its singleton values are finite because ρ_n≤ρ_1.

If A∈Fin(ρ_N) for some N, then ρ_n(A)≤ρ_N(A)<∞ for n≥N, and the remaining capped terms in (7) are bounded by N. Conversely if A is in none of the Fin(ρ_n), then each ρ_n(A)=∞, so the terms in (7) equal n and the supremum is infinite. We have proved

\[
              \operatorname{Fin}(\Psi)
                    =\bigcup_{n\ge1}\operatorname{Fin}(\rho_n)
                    =\bigvee_{i\ge1}I_i.
\]

Thus **every countable join** of B-ideals (with the properness convention noted above) is B-representable by a canonical common-envelope/cap formula. This is stronger than the square-sum question and does not rely on an unproved preservation of a single original submeasure under infimal convolution.

## 3. Finite joins of C-ideals

For the same finite family φ₁,…,φ_r and ρ of (1), one has also
\[
                    \operatorname{Exh}(\rho)=
                    \operatorname{Exh}(\phi_1)\sqcup\cdots\sqcup
                                        \operatorname{Exh}(\phi_r).
\tag{8}
\]
Here Exh(φ)={A:φ(A∖[0,n])→0}. The inclusion of the right side in the left follows by applying the lower inequality of (2) to the tails of a witnessing partition.

For the converse take A∈Exh(ρ). Choose a strictly increasing sequence of integers n_k, k≥0, tending to infinity and satisfying ρ(A∖[0,n_k])≤2^{-k}/r. On each finite block F_k=A∩(n_k,n_{k+1}] use partition (6), obtaining F_{k,i} with ∑_i φ_i(F_{k,i})≤2^{-k}. Assign the finite initial set up to n₀ arbitrarily, and let A_i be the union of the i-th pieces. For each N, subadditivity and lower semicontinuity give
\[
                     \phi_i(A_i\setminus[0,n_N])
                           \le\sum_{k\ge N} \phi_i(F_{k,i})
                           \le\sum_{k\ge N}2^{-k}\longrightarrow0.
\]
For detail, apply subadditivity to finitely many consecutive blocks and then pass to their infinite union via increasing finite truncations, using lsc. Thus A_i∈Exh(φ_i), proving (8). In particular the finite join is again represented by a non-pathological lsc submeasure via Exh. By the source §2 equivalence of C-ideals with non-pathological analytic P-ideals, this proves finite-join closure for C-ideals as well. We make no claim of countable-join closure for C-ideals (the analytic P-ideal condition itself need not survive that operation).

## 4. Consequences answering Q5.32 and Q-coloring ideals

Non-pathological submeasures and their finite-value ideals restrict to arbitrary subsets: restrict every dominated measure to the subset. Thus if I is a square sum of two B-ideals and Y is I-positive, I restricted to Y is already non-pathological, by (3). This answers Question 5.32 affirmatively with X=Y itself, not merely with a smaller positive X.

For the source's compare-order colorings, its Theorem 5.25 represents the homogeneous-set ideal as the square sum of the two B-ideals associated with the opposite homogeneous families. Hence every such ideal is non-pathological, not only the asymmetric instances explicitly obtained there. In particular, if θ:ω→Q is a bijective enumeration and the Sierpiński/Q-coloring gives color 1 to {m,n}, m<n, exactly when θ(m)<θ(n), its ideal is the square sum of the two B-ideals described immediately after source Definition 5.28. By (3) the entire Q-coloring ideal is non-pathological. Moreover every restriction remains non-pathological; in this case properness of the whole ideal follows also because finitely many monotone sequences cannot exhaust the rationals (each monotone sequence has at most one accumulation point in the extended real line).

This resolves the unnumbered issue before Proposition 5.31, and the d=2 instance of both questions in Question 5.37. It does not claim a solution for the higher-dimensional Devlin-type Q_d-colorings with d>2, for which the same finite-join representation into known non-pathological components has not been established here.

## 5. Attribution and priority caveat

The source's precise square-sum convention is in [its Preliminaries, PDF p. 4](https://arxiv.org/pdf/2501.15643#page=4); Questions 5.27 and 5.32 concern that same-domain operation. Its §2 recalls the non-pathological submeasure equivalences with B-ideals and C-ideals. The previous work of Martínez et al., [*Pathology of submeasures and Fσ ideals*](https://doi.org/10.1007/s00153-024-00910-z), is the standard representation/extremal-submeasure background. The argument above uses standard finite-dimensional bilinear minimax, not a new minimax theorem. Its contribution is the pointwise minimum common-measure envelope, uniform fractional rounding, and compact passage to arbitrary sets; this yields the requested closure and the countable-join and Exh consequences.

The primary source and its revision listing, repository search, indexed question-specific and non-pathological-ideal join/sum searches (including the Martínez and Filipów–Tryba literature and indexed AI-math archives) were checked on 31 December 2026. No matching proof of the requested join closure was located in that bounded search. Indexed open-problem pages still describe global Q-coloring non-pathology as unresolved. Direct exhaustive WRS/Hexagon and all prior unpublished work were unavailable, so this is a candidate paper proof rather than a guaranteed first-discovery or formal/peer-reviewed claim.
