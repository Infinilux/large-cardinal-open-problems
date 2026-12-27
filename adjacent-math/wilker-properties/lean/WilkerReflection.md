# Wilker upper-Vietoris reflection (Question 5.4)

The theorem WilkerProperties.wilker_of_upperVietoris proves the ordinary
Wilker implication from the upper Vietoris hyperspace to its base space.
It uses the actual generated topology on nonempty compact saturated subsets.
No separation, countability or T₀ assumptions are imposed.

The map x ↦ ↑x is continuous by its preimages on box-open sets. Compactness
of the union of a compact hyperspace family is proved here, by first choosing
a finite subcover for each member and then taking a finite subcover of that
family by the resulting box-open sets. This gives the exact Wilker witnesses.

Lean 4.36.0 / Mathlib v4.36.0. In a Mathlib checkout, run
lake env lean --root="$DIR" --trust=0 -DwarningAsError=true "$DIR/WilkerReflection.lean"
with DIR the absolute directory of the source. Exit 0, with only propext,
Classical.choice and Quot.sound.
