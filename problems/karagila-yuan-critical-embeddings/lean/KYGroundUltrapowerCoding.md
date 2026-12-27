# Ground normal-measure ultrapower: §2 sequence closure and dense-set codes

This file uses mathlib `Filter.Germ` at an actual ultrafilter, i.e. the quotient of representative functions by almost-everywhere equality. It concerns the **ground** normal-measure ultrapower, not the separate derived-measure ultrapower inside the symmetric model.

* `containsTails_of_completeBelow` derives all strict tails from nonprincipality and κ-completeness on the standard index type `κ.ord.ToType`.
* `seedInitialIso` proves that pressing down makes the constant classes exhaust the initial segment below `[id]`. `ambientSeedInitialIso` proves the same assertion in the full ambient order germ, by truncating the representative on the measure-small set of indices outside the original initial segment. The ambient order can be the ordinal type and the endpoint κ. Then `ambientSeed_lt_constant_endpoint` places this class strictly below the endpoint class `j(κ)`. In a transitive ordinal collapse the class has ordinal value κ.
* `standard_ground_normal_sequence_coding` chooses representatives for an arbitrary external κ-sequence of classes. At α it encodes only the α-sequence of the representative values; the resulting **single quotient object** has length `[id]` and the prescribed evaluation at each point of its entire domain. `GroundSequenceCoding` supplies only the ground graph constructor and its length/evaluation laws, not any closure of the target. In the actual ground model this constructor is the usual function graph. The same argument applies to a κ-length list of members even if the individual representative ranks are unbounded in any fixed small fragment.
* `wellFounded_internalMem` transfers well-foundedness of the ground relation to the quotient relation using countable completeness. `internalMem_extensional` transfers extensionality, using the directly proved subset step of Łoś.
* `internalSubset_has_powerset_code` shows every internal subset of `j(P)` has a total ground function code into the powerset of `P`. Otherwise a representative of counterexamples on a measure-one set would be an internal member violating the subset relation. The ground powerset and its extensional coding are explicit inputs; there is no target powerset closure premise.
* `dense_family_bound_from_ground_powerset` obtains the actual κ⁺ cardinal bound once the dense family has its injection into these internal subsets (in the application, by inverse image along the tail projection).

The theorem is in a typed ground-object interface. It does not construct the full proper-class ground universe or effect its global transitive collapse in Lean, and does not independently formalize those membership encodings, rank/fixation, or the eventual symmetric lifting theorem.

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Compile `UniformSupportTail` first, with its olean on `LEAN_PATH`, and then:

```sh
lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/KYGroundUltrapowerCoding.lean
```

All audited theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
