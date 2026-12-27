# §5: orbit-union sequence in the evaluated W

`KYFinalRankTail.lean` transports equality of actual Kuratowski graph
values above a fixed bound by pure membership-language elementarity.
Its high-coordinate corollary accepts a separate bound for each branch:
there is no assumed common bound on all support.
The same module transfers coordinate unboundedness and extracts a high
coordinate given the ground κ as a member of the image of the source
cutoff.

`KYFinalRankOrbit.lean` uses `Name.glue` on each candidate name and
`GroundChoiceSequences.actualSeqName` on the resulting sequence. It
proves that the single H_m support works for the whole graph, that
hereditary symmetry survives, that the interpreted object really is the
ω-indexed Kuratowski graph, and that relative countable closure fails for
the target. Its main theorem obtains equality of active branch values
from actual image-graph pair membership and the transported tail formula,
not as an assumed agreement predicate.

Inputs still external to this assembly:

1. §4: source row graphs and their functional/domain clauses; the
   contradiction for local *forced* choice must yield no actual choice
   graph in W by the symmetric truth theorem.
2. §5: the ground-admitted candidate names for membership in the
   evaluations of e(f_n) at η. The descendant-name tool supplies the
   construction schema; the forcing truth, equivariance, and ground
   admission of the selected formulas/names (and specifically the
   countable orbit-sequence name) must be instantiated in the actual
   symmetric system.
3. §5: a graph of canonical coordinate choices for each block has to be
   admitted at the rank cut, its translates must have actual bounded-tail
   agreement, and the active branches must meet the stated image-graph
   membership condition. The top-level theorem also takes the actual
   selected values in the intended row of e(C).
4. Fixedness of the bound ordinals and ω and selection of η above κ come
   from the critical point hypotheses. The tail module verifies the
   cofinality transfer once κ lies in the image of the cutoff; it does not
   start from the existence of a measurable cardinal.

Build `KYFinalRankTail` after the three earlier rank modules and build
`KYFinalRankOrbit` after it, `KYActualNameGluing`, and
`GroundChoiceSequences`.
