# Every characterized subgroup is I-characterized for analytic P-ideals

Source: Lingsheng Zhong, Zhongbao Tang, Bin Zhao, [Statistically characterized subgroups of topological abelian groups](https://arxiv.org/abs/2612.37061), Question 3.15. Full affirmative answer. Paper proof, external review pending.

Let I be a proper ideal on N containing all finite sets. For a sequence u of continuous characters of a topological abelian group G, write s_u(G) for the subgroup where u_n(x) tends to 0 in the circle, and s^I_u(G) for the subgroup where for each ε>0 the set of n with ||u_n(x)||>=ε belongs to I. The families of these subgroups are Char(G) and Char_I(G), respectively.

**Theorem.** For every proper analytic P-ideal I and every topological abelian group G, Char(G)⊆Char_I(G). In fact the same sequence transformation works for arbitrary functions into any pointed metric space, whenever the ideal admits disjoint nonempty finite blocks such that no infinite union of these blocks belongs to I.

## Proof

By Solecki's representation theorem for analytic P-ideals, I=Exh(φ) for a lower semicontinuous submeasure φ on N. By definition A∈Exh(φ) iff lim_m φ(A minus {1,...,m})=0. Properness implies that the tail limit for N is strictly positive (possibly infinity). Choose a finite δ>0 strictly smaller than that limit. Inductively, after selecting previous finite blocks, choose a finite nonempty block B_n entirely beyond their largest index with φ(B_n)>δ: the full tail has submeasure >δ and lower semicontinuity makes its submeasure the supremum of the measures of finite initial truncations. Any infinite union of B_n has tail submeasure >=δ at every cutoff, and is not in I. Finite unions are finite and belong to I.

Given any character sequence u_n, form v_k=u_n on B_n and take v_k to be the trivial character on all unused indices. Every v_k is a continuous character. For any x and ε>0, the v-bad set is exactly the union of B_n over the u-bad indices n. If u_n(x)→0 then every such union is finite and belongs to I. Conversely, failure of ordinary convergence produces an ε and infinitely many bad indices, whose block union is not in I. Thus s_u(G)=s^I_v(G), with the same ideal I, and the construction works for every G without compactness, metrizability or countability hypotheses.

This proves the requested inclusion. In the more general function formulation use the pointed constant value on unused indices. The same proof works for any proper ideal admitting the stated finite-block property, without any submeasure representation.
