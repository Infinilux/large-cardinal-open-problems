# Collection → Replacement in the interpreted W

`KYReplacement.lean` uses the actual first-order forcing relation, the ground-admitted hereditarily symmetric pool, and its actual valuation.

* `WitnessCollection` specifies an F-independent small pool of admitted names: whenever a strengthening of an immediate input condition already forces the relation with some admitted output name, the pool supplies a witness at that same condition.
* `exists_small_witnessCollection` constructs a small pool in the ambient metatheory by choosing one witness per eligible condition and immediate input child. This neither proves that the pool is an object of the ground model nor proves ground admission of the image name.
* `orbitPool` enlarges the witnesses under one common supporting subgroup. `imageName_hs_orbit` proves that the actual image name is hereditarily symmetric even though the individual witnesses need not share a support. The image name uses strengthened input conditions and the genuine forcing clause.
* `val_image_sound_cover` proves that all image elements are related to an input, and every input with a W witness has an image witness. This is the collection part.
* `replacement_from_collection` and `replacement_actualW` prove the Replacement instance for an arbitrary internally total, single-valued first-order relation. The latter is expressed directly with W objects and W satisfaction.

The remaining ground-code hypothesis `imageGround` is membership/admission of the explicitly constructed image name for each possible support stage. It is not a hypothesis about truth or Replacement in W. Proving it for the particular coded ground arena would require the ground collection/definability construction; ambient smallness alone cannot discharge it.

Verified with Lean 4.36.0, Mathlib v4.36.0, `--trust=0 -DwarningAsError=true`. All audited theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
