# The directed Hausdorff isometry group in Lean

This formalizes Section 1 of
[`IsometriesAndDirectedGeodesics.md`](../paper/IsometriesAndDirectedGeodesics.md)
for every metric base space. The hyperspace contains **all** nonempty
compact sets. The asymmetric distance is the attained maximum on the
source set of the distance to the target set.

- `LeftHausdorff.directed_maximum` checks that the extended-distance
  supremum used in the definition equals the usual real maximum.
- `LeftHausdorff.directed_eq_zero` proves that zero directed distance is
  exactly inclusion in the target.
- `LeftHausdorff.image_from_base` proves that every directed isometry
  agrees with direct image by its induced base isometry.
- `LeftHausdorff.groupIso` gives the actual multiplicative equivalence
  between the two groups, with inverse obtained by restricting to
  singletons.
- `LeftHausdorff.doubleton_asymmetry` checks the ordered values
  0 and d(y,x)>0 for {x} and {x,y} when x≠y.

The paper's directed geodesic constructions and the general implications
of its Finsler definitions are not formalized here.

Lean 4.36.0, Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
Run `lake env lean --trust=0 -DwarningAsError=true /absolute/path/LeftHausdorffGroup.lean`
from a built Mathlib workspace. All printed axioms are standard
(`propext`, `Classical.choice`, `Quot.sound`).
