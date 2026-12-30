# Pointwise ideal convergence of nontrivial characters on a compact group

Source: Zhong–Tang–Zhao, [Statistically characterized subgroups of topological abelian groups](https://arxiv.org/abs/2612.37061), Question 4.3. Negative answer even for a compact metrizable zero-dimensional group. Paper proof, external review pending.

Let G=∏_{k≥1} F₂^k with product topology and additive group law. Index N by successive finite blocks B_k of all nonzero linear forms f:F₂^k→F₂, so |B_k|=2^k−1. For each f in B_k define the continuous character u_(k,f)(x)=f(x_k)/2 mod 1. Every such character is nontrivial.

For v∈F₂^k define H_v={f∈B_k:f(v)=1}. For any A⊆B_k let c_k(A) be the smallest number of vectors v whose H_v cover A. This is a finite monotone subadditive set function, zero at the empty set. A family of H_v covers all B_k iff the corresponding vectors span F₂^k: failure to span gives a nonzero linear functional vanishing on the span, and if they span no nonzero functional vanishes on all. Consequently c_k(B_k)=k, while c_k(H_v)<=1.

Set φ(A)=sup_k c_k(A∩B_k)/k for A⊆N. It is a lower semicontinuous submeasure, because it is a supremum of finite-coordinate functions, is monotone and subadditive, and is zero at the empty set. Let I=Exh(φ), an analytic P-ideal by Solecki's standard representation theorem (the Exh direction). Explicitly,
    
    I = {A : c_k(A∩B_k)/k → 0}.

Indeed removing a sufficiently long initial segment deletes only whole finite blocks and possibly a part of one, and the supremum over subsequent full blocks controls the tail in both directions. The ideal contains every finite set and is proper because the full block cost is 1 for all k.

For every x∈G and 0<ε<=1/2, the indices in B_k with ||u_n(x)||>=ε form exactly H_{x_k}, of normalized cost at most 1/k. Thus this bad-index set lies in I, and for ε>1/2 it is empty. Hence the I-characterized subgroup s^I_u(G) is all of G. On the other hand the support {n:u_n!=0} is N, not in I. The forward implication of the proposed equivalence fails under all the required hypotheses; its reverse remains trivially true by heredity of I.

The construction also shows explicitly why a proof relying on normalized counting measures or ordinary dominated convergence need not generalize to arbitrary analytic P-ideals: each halfspace may contain about half the block but have arbitrarily small submeasure cost.

## Stronger classification: every infinite compact abelian group admits a counterexample

Let G be any infinite compact abelian group. Its dual is infinite, by character separation (Pontryagin duality). For each k choose Q_k=k+7 and a finite family of Q_k^k+1 distinct characters χ_i such that every nonzero ordered difference χ_i−χ_j avoids the finite set of characters already used in earlier blocks. This is possible greedily: each new χ must avoid the previously selected χ_i and finitely many translates determined by earlier differences. Let B_k consist of all these ordered differences, repetitions removed. The B_k are disjoint finite sets of nontrivial characters.

For x∈G let H_x^k={χ∈B_k:||χ(x)||>=2/Q_k}. Every nontrivial character has a value of circle distance at least 1/3: its compact image is a nontrivial closed circle subgroup, hence either the circle or finite cyclic of order at least two. Therefore the H_x^k cover B_k. Define c_k(A) as the minimum number of these sets covering A, and C_k=c_k(B_k).

For any k points x_1,...,x_k, place the Q_k^k+1 evaluation vectors (χ_i(x_1),...,χ_i(x_k)) into the Q_k^k equal boxes of side length 1/Q_k in the circle cube, using half-open intervals in [0,1). Two occupy the same box. Their difference χ in B_k has circle norm <1/Q_k at all k points, and hence escapes all k sets H_{x_j}^k. This proves C_k>k.

Use the submeasure φ(A)=sup_k c_k(A∩B_k)/C_k and its exhaustion ideal as before. For every x and fixed ε>0, all sufficiently large k satisfy 2/Q_k<=ε, so the block bad set is contained in H_x^k and has normalized cost <=1/C_k→0. Every character in the resulting enumerated sequence is distinct and nontrivial, yet every point of G is an I-convergence point. Conversely for finite G and any proper ideal containing the finite sets, if every point is an I-convergence point then the entire character support lies in I: choose ε>0 smaller than the minimum positive distance among possible character values on G, and take the finite union of the bad sets over x∈G. Thus **a counterexample for some analytic P-ideal and some character sequence exists exactly when the compact abelian group is infinite**.

For G=T one can even take strictly increasing positive integer characters. Choose integer blocks B_k={L_k,2L_k,...,Q_k^k L_k} with L_{k+1}>Q_k^k L_k. The same pigeonhole argument on multiples of L_k times k given circle points finds an integer 1<=n<=Q_k^k with all ||n L_k x_j||<1/Q_k (take the Q_k^k+1 multiples 0,...,Q_k^k and subtract two in the same box). The H_x^k cover the block because each positive integer character is surjective. Use the same normalized cover cost and concatenate the blocks in increasing order. This also gives a negative instance of the analytic P-ideal part of Filipów–Kwela–Leonetti–Tryba [arXiv:2607.12192v2](https://arxiv.org/abs/2607.12192), Question 2.19. The full classification of which fixed ideals have the property remains separate.

## Positive counterpart: nonpathological submeasure representations

Suppose I=Exh(φ) for a nonpathological lsc submeasure φ, i.e. φ is the pointwise supremum of nonnegative finitely additive measures dominated by φ. Then the proposed equivalence *does* hold for every compact abelian G.

Otherwise the support A of the sequence is not in I, so for some δ∈(0,1) every tail has submeasure >δ. Lower semicontinuity gives finite E_k⊆A beyond index k of submeasure >δ. Nonpathologicality supplies a measure dominated by φ with μ(E_k)>δ; restrict it to E_k and scale down if necessary, obtaining a finitely supported measure μ_k≤φ, with δ<μ_k(E_k)<=1.

If all x∈G are I-convergence points, S_k(x)=sum_{n∈E_k} μ_k({n}) |exp(2πi u_n(x))−1|² tends pointwise to zero. Indeed for any positive threshold ε in the absolute exponential difference, the good part is bounded by ε² and the bad part by four times φ of the bad set beyond index k, tending to zero since that bad set belongs to Exh(φ) (use continuity at 0 on the circle). Also 0<=S_k<=4. Dominated convergence under normalized Haar measure gives integrals tending to zero. Orthogonality of nontrivial characters instead gives integral S_k=2 μ_k(E_k)>2δ, a contradiction. The reverse implication is immediate. In particular the counterexample ideals above have no nonpathological lsc representation.
