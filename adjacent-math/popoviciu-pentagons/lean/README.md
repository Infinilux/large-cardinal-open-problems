# Popoviciu's pentagons: exact $k=10$ certificate

`PopoviciuK10.lean` checks the rational counterexample in
[the paper proof](../paper/Conjecture1Counterexample.md) to Conjecture 1 of
[Mabry–Nikonorov](https://arxiv.org/html/2612.31904v1#S3.SS2).

Run with Lean 4.36.0 (no Mathlib or other package dependencies):

```sh
lean -DwarningAsError=true PopoviciuK10.lean
```

The module verifies the strict oriented edge tests for both pentagons; the
10:1 side subdivision; the five line incidences, their transverse consecutive
intersections, and strict containment; and the exact rational shoelace areas.
In particular the inner-to-outer area ratio is
`1122108055829 / 6879493464594 > 4/25`.

The root exclusion is not a computation restricted to rationals:
`explicit_ratio_exceeds_every_root` holds in an arbitrary linearly ordered field.
The proof clears the denominator of the source's equation (7), shifts the
input to the nonnegative variable `3025*z - 484`, and checks the resulting
polynomial has positive constant and nonnegative remaining terms. It applies
to every root, without assuming root existence or reconstructing the maximum
root.

The geometry is encoded through homogeneous coordinates, determinant signs
and rational shoelace sums; the file does not import an analytic Euclidean
area or real-polygon library, nor formalize the large-`k` limit argument.
The axiom reports use only Lean's standard foundational axioms. The computation
uses kernel reduction, not native compilation as a proof oracle.

