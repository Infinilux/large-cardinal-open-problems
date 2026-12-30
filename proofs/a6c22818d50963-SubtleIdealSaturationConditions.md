# Conditional non-saturation results for the subtle ideal

**Status:** sufficient conditions only; Cody Q7.3 remains unresolved here. Source: Brent Cody, *Large cardinal ideals*, Theorem 4.1 and Q7.3, https://arxiv.org/pdf/2102.09591#page=35.

Let κ be subtle and not weakly compact, and I its subtle ideal. In ZFC a measurable cardinal is weakly compact, so κ is not measurable. Every I-positive set splits into two I-positive pieces: otherwise the dual of I restricted to that set would be a normal measure (the argument of Corollary 4.2 in the source).

## 1. A necessary tree for saturation

More generally, let κ be inaccessible and I be a κ-complete ideal such that every positive set splits into two positive pieces. If I restricted to some positive S is κ-saturated, there is a κ-Suslin tree.

Proof: use the binary positive-set splitting construction of Tarski's Theorem 4.1. Start at S. At each successor level split every retained positive set into two disjoint positive pieces. At a limit level α<κ, retain exactly the binary paths whose intersection of preceding sets is positive. Inaccessible κ gives 2^|α|<κ; the intersections indexed by paths partition S (discarding null pieces from earlier levels), and by κ-completeness the total discarded part is null. More precisely, below any retained node, at each later level its set is covered, modulo a null set, by fewer than κ many retained intersections, so there is a retained extension. Thus every level is nonempty; each level has size less than κ.

An antichain of nodes yields pairwise disjoint positive sets, hence cannot have size κ by κ-saturation. A branch of length κ is also impossible: taking the unused sibling of each successor step on that branch gives κ incomparable positive nodes. The tree therefore has neither a κ-chain nor a κ-antichain, and is κ-Suslin.

Consequently if a subtle κ has no κ-Suslin tree, its subtle ideal is nowhere κ-saturated. The absence of such trees, rather than full weak compactness, suffices for this argument. The existence of suitable κ-Suslin trees is not ruled out by subtlety alone, so this conditional conclusion does not answer Q7.3.

## 2. A stronger tree obstruction

Suppose κ has a κ-Aronszajn tree T with no κ-Suslin subtree. No normal κ-complete ideal J on κ can be κ-saturated. Otherwise its quotient forcing is κ-cc and J is precipitous (the standard saturated-ideal generic ultrapower theorem, since κ-saturation implies κ⁺-saturation). In the generic extension use its well-founded ultrapower j with critical point κ. Encode T in V_κ level by level. Then a node of j(T) at level κ gives a cofinal branch through T, using j's fixation of the lower levels and normality.

Choose a condition and a name b for that branch, and form the ground subtree consisting of all nodes t whose Boolean value for t∈b below that condition is nonzero. It has a node on every level, is closed under predecessors, and cannot have a κ-chain since it is a ground subtree of T. Incomparable nodes yield pairwise disjoint nonzero Boolean values, so the κ-cc rules out a κ-antichain. This is a κ-Suslin subtree of T, contradiction.

The hypotheses do not show that every subtle non-weakly-compact κ admits a tree with this additional property.

## 3. An inner-model sufficient condition

As a standard consequence of the saturated-ideal theorem, if κ is not measurable in any inner model (for example if V=L), then a κ-complete ideal on κ cannot be κ-saturated on any of its positive sets. Otherwise restriction to such a set would be κ⁺-saturated and hence precipitous, yielding an inner model with κ measurable. See Jech, *Set Theory*, chapter 22, Theorem 22.33(i), https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/22-saturated_ideals.pdf#page=24. This is an application of a standard theorem, not a separate novel solution.

The original question remains open in the absence of these additional assumptions. The other questions about unrestricted pre-Ramsey reflection and saturation at higher levels should not be counted as solved by the above.
