# First-order Q4.2 ingredients: certified truth and critical closed targets

These are two complementary building blocks, not the assembled Q4.2
sentence or a relative-consistency proof.

**`KYTarskiCertificate.lean`:** `elementaryCheckAt` is a single pure
membership formula checking two Tarski tables for coded set structures
and comparing their truth values on a coded graph of matched
environments. Literal Kuratowski code tables provide syntax
declarations, variable lookup, and extension of assignments. The
tables do not contain an assumed elementary embedding or a truth oracle.
The one formula checks the five Tarski rules simultaneously at every
declared node; it does not impose a depth or arity bound. Lean proves:

- `realize_tarski` and `realize_elementaryCheckAt` characterize the
  exact semantic equations of the formulas.
- `marked_iff_realize` identifies the marked values with genuine
  first-order satisfaction on the set domains for every finite-arity
  pure membership formula.
- `elementary_of_checked_compare` and
  `checked_compare_of_elementary` verify both directions of the
  comparison with full elementarity on exact normalized input tables.
  The reverse direction annotates every unscoped syntax tree with a
  sufficient finite arity. `covers_finite_tuples` needs only one
  initial matched environment pair and closure under prepending a
  parameter and its image.

**`KYCriticalSentenceParts.lean`:** the actual extensional graph
predicate, literal rank-value certificate, exact rank≤κ domain,
ordinal and transitivity predicates, critical movement (fix each lower
ordinal and move κ upwards), and countable closure are all expressed
and verified as pure membership formulas. `omegaAt` defines the least
inductive set, and the actual ω ordinal's ground admission follows
from Infinity, rank closure, and transitivity. The countable-closure
test quantifies over the model's own total sequence graph codes whose
values are in the target, never all external sequences.

**Unfinished assembly.** To use the comparison under the negative
universal quantifier in Q4.2, one must still build and prove complete
the uniformly available internal syntax, assignment and satisfaction
tables for all relevant set structures (including internal formula
codes when working over arbitrary first-order grounds). Their
availability is not assumed by the negative theorem, and the present
certificate soundness does not establish it. The positive side still
needs a first-order claim about the actual normal measure and
ultrapower quotient, not just an elementary graph with an unrelated
measure parameter. No finite-fragment approximation is being passed
off as full internal elementarity.

