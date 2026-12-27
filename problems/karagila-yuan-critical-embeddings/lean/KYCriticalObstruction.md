# Concrete high-row nonclosure

`KYConcreteCriticalObstruction` now takes an elementary embedding of
the actual rank part with a moving κ and fixed lower ordinals. The
cofinal coordinate set yields a high point η in its image, and ordinary
elementarity of the canonical selector yields the row at η. Because the
embedding has an actual graph in W, transitivity puts η in W. The rank
of its ground name bounds its valuation rank, so `KYOrdinalAdmission`
places the ordinal η in the ground under ordinary ground rank closure.
Ground check-name admission then applies to η without admitting every
ambient ordinal name.

The theorem calls the actual local Cohen no-choice result, proves the
translated readout via the same generic and forcing symmetry, and
obtains the entire countable orbit graph when its explicit code is
admitted. It does not assume a chosen high row or a separate active
branch condition. It retains ground name operations/genericity, exact
canonical family data, the actual internal graph of the input embedding,
and ground admission of the assembled orbit sequence. These are
particular hypotheses, not equivalence to the relative consistency
assertion in Question 4.2.

Strict Lean 4.36.0 with the pinned Mathlib and compiled sibling imports.
