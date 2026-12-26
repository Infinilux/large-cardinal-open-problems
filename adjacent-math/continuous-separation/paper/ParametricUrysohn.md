# A parametric Urysohn lemma for CT₄ spaces

Source: Yang–Wu, [Axioms of Continuous Separation](https://arxiv.org/pdf/2608.13086v2#page=30), PDF Problem 9.6 (HTML 9.55), asks for strengthened forms of the Urysohn and Tietze lemmas. Here is a fully simultaneous continuous Urysohn construction; the Tietze extension part remains separate.

**Theorem.** If X is CT₄, and T₄(X) is the subspace of ordered pairs (F,G) of disjoint nonempty closed sets with the product Vietoris topology, there exists a jointly continuous map
    U:T₄(X)×X→[0,1]
with U(F,G,x)=0 for x∈F and U(F,G,x)=1 for x∈G.

Fix a CT₄-map φ assigning continuously to (A,B) a pair of closed sets (R,L) covering X, with A∩R=∅ and B∩L=∅. At initial dyadic endpoints set L₀=F and R₁=G. Suppose for successive constructed dyadics a<b that L_a∩R_b=∅. At their midpoint r set (R_r,L_r)=φ(L_a,R_b). Then L_r∪R_r=X, L_a∩R_r=∅, and L_r∩R_b=∅. Every newly constructed closed pair is nonempty and the recurrence preserves disjointness for successive entries. By induction, L_a⊂L_b for internal b>a (because L_b∪R_b=X and L_a avoids R_b), and R_b⊂R_a for internal a<b. More explicitly, every insertion inherits disjointness with all earlier left sets and all later right sets from these inclusions; induction gives L_s∩R_t=∅ whenever s<t are constructed, including the endpoint sets used. Also F⊂L_r and G⊂R_r for every internal r. Since each of the operations is composition of continuous hyperspace maps on the disjoint-pair domain, each L_r and R_r varies continuously in (F,G).

For dyadic r strictly between 0 and 1, let
    U(F,G,x)=inf{r:x∈L_r},
with infimum 1 for the empty set. This gives the two requested endpoint values. For 0<t<1,
    U<t ⇔ for some dyadic r<t, x∉R_r,
    U>t ⇔ for some dyadic r>t, x∉L_r.
For the first equivalence, membership in an earlier L_s with s<r<t forces avoidance of R_r, while avoidance of R_r forces membership in L_r by the cover. For the second, avoidance of L_r excludes all earlier L_s; conversely if U>t choose t<r<U.

The avoidance relation {(h,x): x∉C(h)} is open whenever C is a continuous Vietoris closed-set map on a parameter space and X is regular: a point outside a closed set has an open neighborhood disjoint from an open neighborhood of that closed set, whose Vietoris upper hit condition provides the parameter neighborhood. A CT₄ space is normal and regular by restriction to singletons (and is T₁ by definition). Consequently the unions of avoidance sets in the two equations are open in T₄(X)×X. These preimages establish joint continuity, including the endpoints by the subspace topology on [0,1].

This strengthens ordinary Urysohn separation by allowing the two arbitrary closed sets and the evaluation point to vary continuously together, using no choice of a separate Urysohn function for each pair. No claim about a jointly continuous Tietze extension operator is made here.
