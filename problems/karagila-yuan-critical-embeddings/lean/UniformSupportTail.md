# Karagila–Yuan uniform supports: §2 group and generic-tail obligations

This independent Lean module formalizes the subgroup-filter pullback and the set-sized order-theoretic generic-tail construction of §2 in `UniformSupportConstruction.md`. It is not a formalization of the entire symmetric extension or of the relative consistency result.

* `blockKernel` fixes the first (n) blocks at **every** coordinate. `mem_blockKernel_iff`, `blockKernel_antitone`, and `blockKernel_normal` verify its pointwise meaning and descending normal chain. `generatedSubgroups_top`, `generatedSubgroups_upward`, `generatedSubgroups_inf`, and `generatedSubgroups_conj` give the normal filter laws.
* `comap_inl_prod` computes the exact first-factor pullback of a product subgroup. `pullback_product_filter` verifies the required direction for all target-filter elements, once the lifted generators have the indicated product factorization.
* `dense_family_cardinal_bound_succ` proves that an injective family of function codes `ι → Set Q` has size at most (κ⁺), when (|ι|=|Q|=κ), (κ) is infinite, and (2^κ=κ⁺). The model-specific existence of these codes is a separate input.
* `ordinal_generic_tail` works for any specified ordinal length (θ≤κ⁺). At each stage below (θ), the entire predecessor segment has cardinality at most (κ). The recursion applies the internal lower-bound hypothesis after using `coded` to establish that this ordinal-indexed chain belongs to the model. It handles successor, limit, zero, and empty-enumeration cases without a separate induction assumption about their shape. Its output is a nonempty upward closed, downward directed forcing filter containing the base condition and meeting every dense set in the designated family.

The following model-specific inputs remain outside this file: the normal ultrapower and (M^κ⊆M); no active forcing at (κ); the Easton-support product and group factorizations, including that the lifted chain generates the lifted filter; internal Easton/Cohen lower bounds and the external dense-set coding/enumeration; and transfer through the symmetric lifting theorem, including amenability and the derived measure. Here `InModel`, `coded`, and `internalClosure` expose exactly which model membership and closure facts the recursion uses. The verification uses no premise asserting a generic filter already exists.

Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:

```sh
lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/UniformSupportTail.lean
```

Axiom audits of the announced results report only `propext`, `Classical.choice`, and `Quot.sound`.
