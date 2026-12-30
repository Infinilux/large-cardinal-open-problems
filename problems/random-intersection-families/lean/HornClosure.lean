import Mathlib.Tactic

/-!
# Deterministic properties of the Horn-rule closure family

Formalization of the deterministic part of the construction in
`problems/random-intersection-families/paper/SupplementRandomIntersectionFamilies.md`
in Infinilux/xiaoti-kuangzuo.

The paper partitions `ℕ` into consecutive finite nonempty blocks
`P₀, P₁, …`, writes `b(j)` for the block index of `j`, and activates
Horn rules `U → j` only for finite nonempty premises `U` with
`j ∉ U` and `b(j) ≤ b(U) = max_{u ∈ U} b(u)`.  For `S ⊆ ℕ`, `c(S)`
is the closure of `S` under the active rules and
`𝒰 = {S : S finite and c(S) = S}`.

Formalized here, for an *arbitrary* block function `b : ℕ → ℕ` whose
initial segments `{j | b j ≤ n}` are finite (the only consequence of
the block partition used) and an *arbitrary* set of active rules
satisfying the eligibility conditions above:

* arbitrary intersections of rule-closed sets are rule-closed;
* `c(∅) = ∅`;
* for finite `S`, `c(S)` lies in the finite initial segment of blocks
  through `b(S)`, hence is finite;
* `𝒰` is countable, closed under intersection, directed under
  inclusion (via `c(A ∪ B)`), and its union is all of `ℕ`.

Not formalized: the random activation probabilities, the extension
property, universality, ultrahomogeneity, and the almost-sure
uniqueness argument.  The existence statement itself is not new (see
the paper's priority note); this file only checks the deterministic
closure properties of the supplementary construction.

No `sorry`, no custom axioms.
-/

namespace HornClosure

/-- A Horn-rule system on `ℕ`: a block function `b` with finite initial
segments, and a set of active rules `U → j` whose premises are finite
and nonempty, with `j ∉ U` and `b j` no later than the latest block
meeting `U`. -/
structure HornSystem where
  /-- Block index of each natural number. -/
  b : ℕ → ℕ
  /-- Every initial segment of blocks is finite. -/
  finite_initial : ∀ n : ℕ, {j : ℕ | b j ≤ n}.Finite
  /-- The active Horn rules: `active U j` is the rule `U → j`. -/
  active : Finset ℕ → ℕ → Prop
  /-- Eligibility of active rules, as in the paper. -/
  active_spec : ∀ (U : Finset ℕ) (j : ℕ), active U j →
    U.Nonempty ∧ j ∉ U ∧ b j ≤ U.sup b

namespace HornSystem

variable (H : HornSystem)

/-- A set is rule-closed if it contains the conclusion of every active
rule whose premise it contains. -/
def Closed (S : Set ℕ) : Prop :=
  ∀ (U : Finset ℕ) (j : ℕ), H.active U j → ↑U ⊆ S → j ∈ S

/-- The closure `c(S)`: the smallest rule-closed superset of `S`,
defined as the intersection of all rule-closed supersets. -/
def closure (S : Set ℕ) : Set ℕ :=
  {x | ∀ T : Set ℕ, S ⊆ T → H.Closed T → x ∈ T}

theorem subset_closure (S : Set ℕ) : S ⊆ H.closure S :=
  fun _ hx _ hST _ => hST hx

theorem closure_min {S T : Set ℕ} (hST : S ⊆ T) (hT : H.Closed T) :
    H.closure S ⊆ T :=
  fun _ hx => hx T hST hT

theorem closure_closed (S : Set ℕ) : H.Closed (H.closure S) := by
  intro U j hrule hU T hST hT
  exact hT U j hrule (fun x hx => hU hx T hST hT)

theorem closure_mono {S T : Set ℕ} (h : S ⊆ T) :
    H.closure S ⊆ H.closure T :=
  H.closure_min (h.trans (H.subset_closure T)) (H.closure_closed T)

theorem closure_idem (S : Set ℕ) :
    H.closure (H.closure S) = H.closure S :=
  Set.Subset.antisymm
    (H.closure_min (Set.Subset.refl _) (H.closure_closed S))
    (H.subset_closure _)

theorem closed_iff {S : Set ℕ} : H.Closed S ↔ H.closure S = S :=
  ⟨fun hS => Set.Subset.antisymm
      (H.closure_min (Set.Subset.refl _) hS) (H.subset_closure S),
   fun h => h ▸ H.closure_closed S⟩

/-- Arbitrary intersections of rule-closed sets are rule-closed. -/
theorem closed_sInter {𝒯 : Set (Set ℕ)} (h𝒯 : ∀ T ∈ 𝒯, H.Closed T) :
    H.Closed (⋂₀ 𝒯) := by
  intro U j hrule hU T hT
  exact h𝒯 T hT U j hrule (fun x hx => Set.mem_sInter.mp (hU hx) T hT)

theorem closed_inter {A B : Set ℕ} (hA : H.Closed A) (hB : H.Closed B) :
    H.Closed (A ∩ B) := by
  intro U j hrule hU
  exact ⟨hA U j hrule (fun x hx => (hU hx).1),
         hB U j hrule (fun x hx => (hU hx).2)⟩

/-- The empty set is rule-closed, since every premise is nonempty. -/
theorem closed_empty : H.Closed (∅ : Set ℕ) := by
  intro U j hrule hU
  obtain ⟨⟨u, hu⟩, -, -⟩ := H.active_spec U j hrule
  exact absurd (hU (Finset.mem_coe.mpr hu)) (Set.notMem_empty u)

/-- `c(∅) = ∅`. -/
theorem closure_empty : H.closure (∅ : Set ℕ) = ∅ :=
  H.closed_iff.mp H.closed_empty

/-- The initial segment of blocks through `n` is rule-closed: a rule
can never introduce a later block than its premise. -/
theorem closed_initial (n : ℕ) : H.Closed {j : ℕ | H.b j ≤ n} := by
  intro U j hrule hU
  obtain ⟨-, -, hjb⟩ := H.active_spec U j hrule
  refine hjb.trans ?_
  refine Finset.sup_le ?_
  intro u hu
  exact hU (Finset.mem_coe.mpr hu)

/-- For finite `S`, the closure `c(S)` lies in the finite initial
segment consisting of the blocks through `b(S)`. -/
theorem closure_finset_subset_initial (S : Finset ℕ) :
    H.closure ↑S ⊆ {j : ℕ | H.b j ≤ S.sup H.b} := by
  refine H.closure_min ?_ (H.closed_initial _)
  intro x hx
  exact Finset.le_sup (f := H.b) (Finset.mem_coe.mp hx)

/-- For finite `S`, the closure `c(S)` is finite. -/
theorem closure_finset_finite (S : Finset ℕ) :
    (H.closure ↑S).Finite :=
  (H.finite_initial _).subset (H.closure_finset_subset_initial S)

/-- The family `𝒰` of finite closed sets, as a set of finsets. -/
def family : Set (Finset ℕ) :=
  {S | H.closure ↑S = ↑S}

theorem mem_family {S : Finset ℕ} :
    S ∈ H.family ↔ H.Closed ↑S :=
  H.closed_iff.symm

theorem empty_mem_family : (∅ : Finset ℕ) ∈ H.family := by
  rw [H.mem_family]
  simpa using H.closed_empty

/-- `𝒰` is countable. -/
theorem family_countable : H.family.Countable :=
  Set.to_countable _

/-- `𝒰` is closed under intersection. -/
theorem family_inter_mem {A B : Finset ℕ}
    (hA : A ∈ H.family) (hB : B ∈ H.family) : A ∩ B ∈ H.family := by
  rw [H.mem_family] at hA hB ⊢
  rw [Finset.coe_inter]
  exact H.closed_inter hA hB

/-- The closure of a finset, packaged as a member of `𝒰`. -/
noncomputable def closureFinset (S : Finset ℕ) : Finset ℕ :=
  (H.closure_finset_finite S).toFinset

theorem coe_closureFinset (S : Finset ℕ) :
    ↑(H.closureFinset S) = H.closure ↑S :=
  Set.Finite.coe_toFinset _

theorem subset_closureFinset (S : Finset ℕ) : S ⊆ H.closureFinset S := by
  intro x hx
  have hx' : x ∈ H.closure ↑S :=
    H.subset_closure ↑S (Finset.mem_coe.mpr hx)
  rw [← H.coe_closureFinset] at hx'
  exact Finset.mem_coe.mp hx'

theorem closureFinset_mem_family (S : Finset ℕ) :
    H.closureFinset S ∈ H.family := by
  show H.closure ↑(H.closureFinset S) = ↑(H.closureFinset S)
  rw [H.coe_closureFinset, H.closure_idem]

/-- `𝒰` is directed under inclusion, using `c(A ∪ B)`. -/
theorem family_directed {A B : Finset ℕ}
    (_hA : A ∈ H.family) (_hB : B ∈ H.family) :
    ∃ C ∈ H.family, A ⊆ C ∧ B ⊆ C :=
  ⟨H.closureFinset (A ∪ B), H.closureFinset_mem_family _,
   (Finset.subset_union_left).trans (H.subset_closureFinset _),
   (Finset.subset_union_right).trans (H.subset_closureFinset _)⟩

/-- The union of `𝒰` is all of `ℕ`, since every singleton has finite
closure. -/
theorem family_union_eq_univ :
    ⋃₀ {S : Set ℕ | ∃ A ∈ H.family, ↑A = S} = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro n
  refine Set.mem_sUnion.mpr ⟨↑(H.closureFinset {n}),
    ⟨H.closureFinset {n}, H.closureFinset_mem_family {n}, rfl⟩, ?_⟩
  exact Finset.mem_coe.mpr
    (H.subset_closureFinset {n} (Finset.mem_singleton_self n))

/-- Summary of the deterministic properties proved in the paper's
construction paragraph: `c(∅) = ∅`; finite sets have finite closure
inside a finite initial segment of blocks; and `𝒰` is countable,
closed under intersection, directed, and covers `ℕ`. -/
theorem deterministic_properties :
    H.closure (∅ : Set ℕ) = ∅ ∧
    (∀ S : Finset ℕ, (H.closure ↑S).Finite ∧
      H.closure ↑S ⊆ {j : ℕ | H.b j ≤ S.sup H.b}) ∧
    H.family.Countable ∧
    (∀ A ∈ H.family, ∀ B ∈ H.family, A ∩ B ∈ H.family) ∧
    (∀ A ∈ H.family, ∀ B ∈ H.family,
      ∃ C ∈ H.family, A ⊆ C ∧ B ⊆ C) ∧
    ⋃₀ {S : Set ℕ | ∃ A ∈ H.family, ↑A = S} = Set.univ :=
  ⟨H.closure_empty,
   fun S => ⟨H.closure_finset_finite S, H.closure_finset_subset_initial S⟩,
   H.family_countable,
   fun _ hA _ hB => H.family_inter_mem hA hB,
   fun _ hA _ hB => H.family_directed hA hB,
   H.family_union_eq_univ⟩

end HornSystem

end HornClosure
