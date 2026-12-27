# The internal ultrapower target is in the same set universe

The collapse used by `InternalFactorCollapse` and the ZF sets used by
the symmetric forcing model were previously presented by separate code
types. This module proves the equivalence of the two extensional set
quotients, preserving and reflecting membership, and transports every
first-order formula across the induced bijection onto the collapse range.

`elementary_ultrapower_zf_target` constructs an elementary diagonal
into a transitive class of the actual Mathlib ZF sets, under the given
internal quotient, derived-lift coding, and W's U-choice. It does not
supply those hypotheses, show they are simultaneously realized by the
specific measurable ground, or claim the exact critical point.

`KYSetRestriction` adds recursive quantifier relativization to a domain
set. It proves that restricting an elementary map at a domain set is
elementary into *all members* of its image domain set, not just the
pointwise image. When the target is transitive, those members are
exactly the members of the actual ZF set. This allows the intended rank
segment restriction once the concrete source rank object and critical
point are identified.
