# Finite feasibility for compact self-map zero properties; finite and one-dimensional classifications

Source: Nguyen–Doan, [arXiv:2612.41146](https://arxiv.org/abs/2612.41146), Question 1. We give an exact metric feasibility criterion and complete classifications for finite sets and compact subsets of the real line. This is a rigorous partial/algorithmic reformulation of the general geometric question; no simple general geometric classification is claimed.

Let C⊂R^n be compact, with 0∈C and n>=1. Consider the property that every continuous f:C→C satisfying ⟨x,f(x)⟩≤0 for x∈∂C has a zero.

## Finite systems with a common continuity modulus

Choose nested finite 2^{-l}-nets D_l⊂C which also contain nested finite 2^{-l}-nets B_l⊂∂C; take their unions dense in the respective sets. Write R=max_{x∈C}||x||. Then the zero property fails exactly when there exist a positive r and a sequence of natural numbers m(k) such that, for every l≥1, the following finite system has a solution a_l:D_l→D_l:

* ||a_l(x)||>=r−2^{-l} for every x∈D_l;
* ⟨x,a_l(x)⟩<=R·2^{-l} for every x∈B_l;
* for each k<=l and x,y∈D_l with ||x−y||<=2^{-m(k)}, one has ||a_l(x)−a_l(y)||<=2^{-k}+2^{1−l}.

Necessity: a continuous zero-free f on compact C has positive minimum norm r and a uniform continuity modulus of the specified form (choose thresholds with non-strict inequalities). At each x in each D_l choose a nearest net approximation a_l(x) to f(x) within 2^{-l}. Triangle and Cauchy–Schwarz inequalities give all three conditions.

Sufficiency: the countable union D=∪D_l is dense in C. For each fixed x in D its values a_l(x) are defined for all sufficiently large l; compactness and a diagonal subsequence in l give limiting values a(x)∈C simultaneously at every x∈D. Passing to the inequalities on this subsequence gives ||a(x)||>=r, the exact boundary sign at every x in ∪B_l, and for every k the same modulus threshold with bound 2^{-k} (eventually l>=k). Thus a is uniformly continuous on D and extends uniquely to C with values in the closed set C. All norm and boundary inequalities persist by density and continuity. This gives the requisite zero-free self-map.

The criterion uses finite distance and inner-product constraints on each net, plus a common modulus. It does not yield a terminating decision algorithm for every compact C or eliminate the modulus quantifier.

## Finite sets: complete classification

For finite C every point is in ∂C, and every map C→C is continuous. The zero property fails iff C has a nonzero point and for every nonzero x∈C there exists nonzero y∈C with ⟨x,y⟩<=0. Necessity is immediate from a zero-free signed self-map. Conversely select such a y independently for each nonzero x, and assign any nonzero value at 0. The resulting map is continuous, zero-free, and satisfies the boundary sign condition. This includes the singleton case separately.

## Real line: complete classification

For compact C⊂R containing 0 the zero property fails iff C contains both a strictly positive and a strictly negative point, and 0 is not a two-sided accumulation point of C.

If C lies entirely on one side of 0 and is not {0}, take its nonzero extreme point on that side (a boundary point). The sign condition at that point forces f there to have the opposite weak sign, and since f maps into C the value must be zero. If 0 is a two-sided accumulation point, the contingent cone T_C(0) equals R (take normalized sequences of both signs and positive scalings). The source's Theorem 8.3 says an exceptional zero-free value must be a nonzero element of its polar, which is impossible.

Conversely suppose C contains p>0 and q<0, and 0 is not a two-sided accumulation point. Define f(x)=q when x>0 and f(x)=p when x<0. Set f(0) to the constant value on the only side accumulating at 0, or to either p or q if 0 is isolated. Since there is a punctured neighborhood at 0 missing the other side, this is continuous at 0; elsewhere it is locally constant. It has no zero and xf(x)<=0 on the entire set C. Thus the characterization is exact.

These results retain all original self-map and boundary conditions. The unrestricted geometry in dimension at least two remains a subject for more explicit structural characterization.
