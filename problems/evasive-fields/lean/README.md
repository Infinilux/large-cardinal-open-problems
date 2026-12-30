# Kuba: total-domain dense complex graph field

This Lean development answers the literal question following Proposition 1 in
Gerald Kuba, *Evasive field extensions*, arXiv:2612.24541v1, §2:
<https://arxiv.org/html/2612.24541v1>.

The final theorem `Kuba.total_dense_graph` produces an actual subfield
of the usual complex numbers and an actual total function ℝ → ℝ such that the
subfield is dense in ℂ and membership is exactly the graph equation.
No additional set-theoretic hypotheses (including regularity of the continuum)
are used. The manuscript's optional strengthening that the intersection with
the real axis is exactly ℚ is **not** asserted by this Lean endpoint.

The proof has five modules:
* `KubaPolynomial`: normalized second-leading coefficient of a product,
  conjugated polynomial and affine substitution.
* `KubaAvoidance`: a nonzero cross-product polynomial whenever the old
  subfield has trivial imaginary-axis intersection and omits the real value.
* `KubaExtend`: finitely many bad real parameters per pair of polynomials,
  cardinal bound, and actual one-generator field extension.
* `KubaRecursion`: well-founded recursion on the initial ordinal of the
  continuum, exact initial-segment cardinal bounds, directed unions and full
  real-part surjectivity.
* `KubaTotalGraph`: nonreality, density, injectivity, explicit function, graph
  equivalence and final unconditional existence theorem.

The use of normalized second-leading coefficients is an alternative to the
pole-reflection argument in the paper proof; polynomial cancellation avoids
any need to choose reduced fractions. Density invokes Mathlib's proved
classification of closed complex subfields.

Use the pinned Mathlib revision and Lean 4.36.0. From an existing matching
Mathlib checkout with compiled imports, copy these five modules into a fresh
directory, and with that directory on LEAN_PATH run `lean --trust=0
-DwarningAsError=true -o <module>.olean <module>.lean` in the order above.
The final file prints its axiom dependencies. All five modules were built
from a fresh directory containing no local .olean artifacts.
