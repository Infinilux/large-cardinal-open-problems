# Atomic forcing, tail interpretation, and hereditary name closure

* `KYAtomicForcing`: recursively defines the three atomic forcing relations
  on genuine names. It proves monotonicity, density closure, equivariance,
  and both directions of the atomic truth lemma on a child-closed pool
  under genericity for the stated dense sets. A globalization lemma
  handles the conditions requiring a dense set below a given condition.
  It does not assert truth for arbitrary first-order formulas.
* `KYFirstOrderForcing`: extends the atomic definitions to first-order
  formulas. It proves truth and symmetry over the evaluations of an
  explicitly admitted, child-closed name pool, assuming genericity for the
  required ground dense sets. It does not prove that these dense sets or
  the admitted pool come from the particular ground model of the paper.
* `KYTailedNames`: recursively evaluates the tail coordinate of a product
  name, then evaluates the result at the head filter. This gives exactly
  evaluation at the product filter. If the embedded automorphism acts
  trivially on the tail and subgroup-filter comap is allowed, the sliced
  name is hereditarily symmetric. This is the name-theoretic step of
  [Karagila–Yuan, Theorem 2.3](https://arxiv.org/html/2401.02951v2#S2);
  it does not yet establish elementarity or amenability of the lifted embedding.
* `KYDescendantNames`: proves a name's full finite-descendant closure is
  small, stable under automorphisms fixing the name, and hereditary. Its
  comprehension constructor gives a genuinely supported name from that
  closure and an equivariant condition predicate. The evaluation lemma
  requires that the condition predicate be sound and complete for the
  intended value, normally proved from a forcing truth lemma.
* `InternalFactorCollapse`: proves the derived-measure factor map is
  injective and preserves and reflects membership. It proves well-foundedness,
  set-likeness and a transitive collapse after giving the specified lift
  and the internal graph/measure coding hypotheses. It does not
  construct the amenable lift or assert a W-coded proper-class collapse.

All five modules compile under Lean 4.36.0 with `--trust=0 -DwarningAsError=true`
and only standard Lean axioms. Compile imports first and place the
location of the resulting oleans on `LEAN_PATH`.
