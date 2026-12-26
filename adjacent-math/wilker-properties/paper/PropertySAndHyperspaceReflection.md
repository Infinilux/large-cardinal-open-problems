# Wilker-type open questions: the order hypothesis and hyperspace reflection

Source: Wang–Tang, [On Wilker-Type Properties](https://arxiv.org/pdf/2611.06060#page=18), Questions 5.4–5.6. We distinguish direct consequences of statements already in the paper, the new cases, and the limited sense in which a countability assumption can be eliminated.

## Question 5.5: a sober codomain and the closure test do not imply sobriety under refinement

Definition 2.7 restricts property S to the pointwise specialization order, but Question 5.5 specifically asks whether its closure test alone, together with sobriety of the codomain, remains sufficient after dropping that order hypothesis for a strictly finer topology. The answer is negative. The following adapts the underlying set and two topologies of the source's Example 4.8, **using different domain and codomain topologies in the identification of the function space**.

Let X consist of one point. Take Y=N∪{∞}, where N includes zero, with the topology σ whose nonempty opens are T_n={m∈N:m≥n}∪{∞}. Its nonempty closed sets are finite initial segments and all of Y; each is the closure of its largest point in the order 0<1<…<∞. Thus Y is sober (and T₀). Identify C(X,Y) with its underlying set Y. Its compact-open topology is σ. Give it the strictly finer topology τ consisting of σ together with all T_n\{∞}.

The refinement satisfies the equality-of-inverse-images closure test in the relevant codomain σ, even for arbitrary nonempty F⊂C(X,Y). Under the singleton identification the test says that, for every V∈σ, g∈V iff F meets V. If g=m<∞, F meets T_m and misses T_{m+1}, so m∈F. If g=∞, F meets every T_n, and these are exactly the τ-neighborhood base at ∞, so ∞∈cl_τ F. Thus g∈cl_τ F whenever the hypothesis of the test is satisfied, including all irreducible families.

Yet (Y,τ) is not sober. Any two nonempty τ-open sets intersect in a finite natural number sufficiently large, so the entire set is irreducible closed. In τ the closure of a finite point m is {0,…,m}, while the closure of ∞ is {∞}. No point has all of Y as its closure. In particular the specialization order is not the codomain order, as permitted by the proposed weakening. This explicitly refutes the implication asked about in Question 5.5.

## Question 5.4: upper Vietoris reflection of W

Question 5.4's Wi cases are already covered by the source's Proposition 4.10 and should not be counted as new. Its additional ordinary Wilker question does have a direct affirmative answer from the compact case of Lemma 4.9 and the argument of Proposition 4.10.

Recall W means that every compact K covered by two open sets U₁,U₂ has compact subsets L_i⊂U_i such that K⊂L₁∪L₂. Assume P_S(X)∈W. The continuous map s:X→P_S(X), x↦↑x satisfies s^{-1}(□U)=U. Given K⊂U₁∪U₂ as above, s(K) is compact and lies in □U₁∪□U₂. Choose compact E_i⊂□U_i in the upper Vietoris space with s(K)⊂E₁∪E₂. Then L_i=∪E_i is compact by Lemma 4.9 (the union of a compact family of compact sets in the upper Vietoris hyperspace is compact). Also L_i⊂U_i, and each x∈K belongs to some L_i, since x∈↑x∈E_i. This proves X∈W. The proof does not require a T₀ assumption, since only continuity of s is needed.

This is the additional upper-hyperspace W implication specifically left open, not an assertion about the lower Vietoris W implication.

## Question 5.6: arbitrarily large counterexamples, retaining the countable core

By Corollary 4.13 take the paper's countable compact T₁ space T₀∈W with P_S(T₀)∉W. Let Y be any nonempty uncountable compact Hausdorff space and T=T₀⊔Y. This compact T₁ space is Wilker: for a compact K and two-open cover, the intersections with the two clopen summands are compact; find the W-witnesses in each summand (Y belongs to W by Proposition 3.8) and take the finite unions. T₀ is a continuous retract of T, mapping all Y to one point of T₀. A continuous map between spaces induces a continuous upper-Vietoris map by taking saturation of its image; saturation of a compact image is compact, and inverse images of the basic upper open □U are □ of the original inverse image of U. These induced maps preserve composition and identities. Therefore P_S(T₀) is a continuous retract of P_S(T), which cannot be in W by Proposition 3.6. Choosing the one-point compactification of a discrete space of any uncountable cardinal gives counterexamples of every uncountable cardinality.

This proves uncountability of the underlying example is no obstruction. It still relies on the countable counterexample as a clopen retract and hence does not answer a stronger interpretation of 5.6 requiring an intrinsically uncountable construction independent of the earlier countable construction.

Status: Questions 5.5 and the additional P_S-W implication of 5.4 settled as precisely stated; the enlarged example of 5.6 has the explicit limitation above. No prior-answer priority or external review claimed.
