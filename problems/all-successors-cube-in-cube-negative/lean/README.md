# No monochromatic cube at a successor cardinal

A Lean 4.36.0 and Mathlib 4.36.0 proof for [Garti, Definition 3.2 and Question 3.3](https://arxiv.org/pdf/1812.05295v1#page=9). See also the [paper argument](../PaperProof.md). Both alternatives and the question about singular cardinals concern the same statement.

* [Cube.not_cic_succ](Cube.lean) proves the failure of cic(κ⁺,κ,2) for every infinite cardinal κ. The definition of CIC uses the inherited order types, with the carrier of each cardinal given by its initial ordinal and two colours encoded by Bool.
* [Cube.successor_cubes](Cube.lean) gives one colouring of the cube on κ⁺. For any three sets, each of size at least κ, each colour occurs on a triple with pairwise distinct coordinates. The sets can overlap.

The proofs take no combinatorial or set-theoretic lemmas as parameters. The sole input apart from κ is ℵ₀ ≤ κ. Cardinal and ordinal operations, well-foundedness, choice and basic cardinal arithmetic come from Lean and Mathlib.

## Proof outline

[Cube/Rank.lean](Cube/Rank.lean) constructs the rank directly. Index the injections into the initial ordinal of κ by the upper endpoint. For each i take the transitive closure of the edges with label at most i. If κ is uncountable, every downward section of this closure has size at most max(ℵ₀, |i + 1|), uniformly in the upper endpoint. For κ = ℵ₀, the sections are finite by well-founded induction. The first index witnessing an edge is first-kind subadditive. Indexing by κ itself is sufficient here.

[Cube/Descent.lean](Cube/Descent.lean) uses the smaller point to resolve equal ranks. The cyclic comparisons of a hypothetical homogeneous box imply that every element of each side lies strictly below an element of the next side. This includes the case where some side has a maximum. Minimize the rank on increasing pairs in two consecutive roles. Three applications of the drop lemma lower that minimum. This variant dispenses with the three cases on suprema in the paper.

The countable case is due to Mills and Prikry. The cyclic descent strategy was also used in [plby's proof of Erdős 1128](https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos1128.lean) for ω₁. For locally small first-kind ranks see [Lambie-Hanson and Rinot](https://arxiv.org/pdf/2106.10730#page=12), citing Shelah. The argument here uses only the first subadditivity inequality. No claim of bibliographic priority is made.

## Check

Use the pinned toolchain in this directory. For a selective cache download the following commands work with a new checkout.

~~~sh
lake exe cache get Mathlib.SetTheory.Cardinal.Arithmetic Mathlib.Data.Set.Finite.Lattice
lake build Cube
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env leanchecker --fresh -v Cube
~~~

[Audit.lean](Audit.lean) prints the exact definitions and the axiom dependencies of both statements and the main lemmas.
