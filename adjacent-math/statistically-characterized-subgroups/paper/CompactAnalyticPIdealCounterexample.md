# Pointwise ideal convergence of nontrivial characters on a compact group

Source: Zhong–Tang–Zhao, [Statistically characterized subgroups of topological abelian groups](https://arxiv.org/abs/2612.37061), Question 4.3. Negative answer even for a compact metrizable zero-dimensional group. Paper proof, external review pending.

Let G=∏_{k≥1} F₂^k with product topology and additive group law. Index N by successive finite blocks B_k of all nonzero linear forms f:F₂^k→F₂, so |B_k|=2^k−1. For each f in B_k define the continuous character u_(k,f)(x)=f(x_k)/2 mod 1. Every such character is nontrivial.

For v∈F₂^k define H_v={f∈B_k:f(v)=1}. For any A⊆B_k let c_k(A) be the smallest number of vectors v whose H_v cover A. This is a finite monotone subadditive set function, zero at the empty set. A family of H_v covers all B_k iff the corresponding vectors span F₂^k: failure to span gives a nonzero linear functional vanishing on the span, and if they span no nonzero functional vanishes on all. Consequently c_k(B_k)=k, while c_k(H_v)<=1.

Set φ(A)=sup_k c_k(A∩B_k)/k for A⊆N. It is a lower semicontinuous submeasure, because it is a supremum of finite-coordinate functions, is monotone and subadditive, and is zero at the empty set. Let I=Exh(φ), an analytic P-ideal by Solecki's standard representation theorem (the Exh direction). Explicitly,
    
    I = {A : c_k(A∩B_k)/k → 0}.

Indeed removing a sufficiently long initial segment deletes only whole finite blocks and possibly a part of one, and the supremum over subsequent full blocks controls the tail in both directions. The ideal contains every finite set and is proper because the full block cost is 1 for all k.

For every x∈G and 0<ε<=1/2, the indices in B_k with ||u_n(x)||>=ε form exactly H_{x_k}, of normalized cost at most 1/k. Thus this bad-index set lies in I, and for ε>1/2 it is empty. Hence the I-characterized subgroup s^I_u(G) is all of G. On the other hand the support {n:u_n!=0} is N, not in I. The forward implication of the proposed equivalence fails under all the required hypotheses; its reverse remains trivially true by heredity of I.

The construction also shows explicitly why a proof relying on normalized counting measures or ordinary dominated convergence need not generalize to arbitrary analytic P-ideals: each halfspace may contain about half the block but have arbitrarily small submeasure cost.
