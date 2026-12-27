# Theorem 2.3: elementary lift and amenability

`KYElementaryLift.lean` uses the first-order forcing truth theorem on
both admitted name pools. It constructs the lifted map on evaluated
sets, proves independence of the representative and proves elementarity
for every formula. The transfer of forcing statements along the ground
embedding and membership of the lifted condition in the product generic
are explicit input data. Reverse preservation follows by applying the
forward argument to negated formulas, so no surjectivity on target
conditions is required. The target value also equals the head evaluation
of the actual tail-interpreted name.

`KYAmenableLiftGraph.lean` constructs the restriction graph from the
entries of a domain name, pairing each child with its lifted, tail-sliced
name. It proves literal hereditary symmetry of that graph name and
identifies its evaluated membership with the graph of the same
elementary lift. `amenableOnDomain` places the graph in the source W
once this explicit graph code is admitted by the ground arena. Ground
forcing definability and graph-code admission must be supplied for the
actual measurable-ultrapower ground embedding; the result does not
assume an elementary lift or an amenable graph as an input.

Both modules pass Lean 4.36.0 strict checks, with only standard axioms.
Compile imports first and pass their olean directory in `LEAN_PATH`.
