# Wilker Question 5.5: compact-open refinement counterexample

WilkerProperties.propertyS_closure_counterexample_Q55 is the full
counterexample in the actual compact-open space of continuous maps from
PUnit to the sober chain with a largest point.

The codomain is T₀ and quasi-sober, with every nonempty closed set given
a generic point. The strictly finer topology on the same function space
is defined by inducing the refined tail topology along evaluation. The
Lean theorem proves the equality-of-inverse-images closure implication
for every family of continuous maps, but also proves the refined topology
is not quasi-sober. Thus it refutes the implication when the requirement
on specialization order is removed. It does not assert property S in the
paper's original order-sensitive sense.

Lean 4.36.0, Mathlib v4.36.0. From the Mathlib checkout, with DIR set
to the absolute source directory:

```sh
lake env lean --root="$DIR" --trust=0 -DwarningAsError=true "$DIR/WilkerCounterexample.lean"
```

Exit 0. Only propext, Classical.choice, and Quot.sound.
