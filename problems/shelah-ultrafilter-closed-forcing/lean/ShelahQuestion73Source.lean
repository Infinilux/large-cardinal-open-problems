import ShelahClosed
import Mathlib.Order.Filter.Cofinite

/-! Explicit source-facing form of Q73, including the paper's literal
inclusion notation as well as the nontrivial strengthening order.
The dual-ideal isomorphisms are expressed using *images* as in §1. -/
open Set Filter Ordinal
namespace ShelahFilters

theorem powerCopy_image_iff (I : Set ℕ → Prop) :
    PowerCopy I ↔ ∃ α : Ordinal.{0}, α<ω₁ ∧
      ∃ e : (pow α).X ≃ ℕ, ∀ A : Set (pow α).X, I (e '' A) ↔ (pow α).small A := by
  constructor
  · rintro ⟨α,hα,e,he⟩
    exact ⟨α,hα,e,fun A => by rw [he,Set.preimage_image_eq _ e.injective]⟩
  · rintro ⟨α,hα,e,he⟩
    exact ⟨α,hα,e,fun A => by
      have ee := he (e ⁻¹' A)
      rwa [Set.image_preimage_eq _ e.surjective] at ee⟩

/-- Literal statement of the condition using the paper's image notion
of ideal isomorphism. -/
def SourceQ (F : Filter ℕ) : Prop :=
  ∃ α : Ordinal.{0}, α<ω₁ ∧
    ∃ e : (pow α).X ≃ ℕ, ∀ A : Set (pow α).X, (e '' A)ᶜ∈F ↔ (pow α).small A

theorem sourceQ_iff (F : Filter ℕ) : SourceQ F ↔ Q F :=
  (powerCopy_image_iff (fun A => Aᶜ∈F)).symm

theorem Q_proper {F : Filter ℕ} (hF : Q F) : NeBot F := by
  apply Filter.neBot_iff.mpr
  intro hbot
  have h := copy_ideal hF
  apply h.2.2.2
  change (Set.univ : Set ℕ)ᶜ ∈ F
  simp [hbot]

/-- The source's rank-one power is the finite-set ideal on ω, up to
the obvious singleton-fiber bijection. This also proves the cofinite
filter is a genuine condition. -/
theorem cofinite_Q : Q (cofinite : Filter ℕ) := by
  have hcount : (1:Ordinal.{0})<ω₁ := (show (1:Ordinal.{0})<ω by simp).trans omega0_lt_omega_one
  have _ : Countable (pow 1).X := pow_countable hcount
  have _ : Infinite (pow 1).X := pow_infinite (by simp)
  obtain ⟨e⟩ : Nonempty ((pow 1).X ≃ ℕ) := nonempty_equiv_of_countable
  refine ⟨1,hcount,e,?_⟩
  intro A
  change Aᶜ ∈ (cofinite : Filter ℕ) ↔ (pow 1).small (e ⁻¹' A)
  rw [Filter.mem_cofinite,compl_compl,pow_one_finite]
  exact ⟨fun h => h.preimage_embedding e.toEmbedding,
    fun h => Set.Finite.of_preimage h e.surjective⟩

theorem Q_contains_cofinite {F : Filter ℕ} (hF : Q F) : F≤cofinite := by
  apply Filter.le_def.mpr
  intro A ha
  have h := copy_fin hF _ (Filter.mem_cofinite.mp ha)
  change Aᶜᶜ∈F at h
  simpa using h

/-- Nontrivial σ-closure: increasing filter families have a common
extension, itself a literal isomorphic copy condition. -/
theorem question73_source (F : ℕ → Filter ℕ) (h : ∀ n, SourceQ (F n))
    (inc : ∀ n m, n≤m → ∀ A∈F n, A∈F m) :
    ∃ G : Filter ℕ, SourceQ G ∧ NeBot G ∧ ∀ n A, A∈F n → A∈G := by
  obtain ⟨G,hG,hGinc⟩ := question73 F (fun n => (sourceQ_iff _).mp (h n))
    (fun n m hnm => Filter.le_def.mpr (inc n m hnm))
  exact ⟨G,(sourceQ_iff G).mpr hG,Q_proper hG,fun n A => Filter.le_def.mp (hGinc n) A⟩

/-- If "ordered by inclusion" is read as literal weak order rather
than the strengthening order, the cofinite filter is already a lower
bound. This covers the alternative convention without confusing it
with the preceding, nontrivial statement. -/
theorem question73_literal_inclusion (F : ℕ → Filter ℕ) (h : ∀ n, SourceQ (F n)) :
    ∃ G : Filter ℕ, SourceQ G ∧ NeBot G ∧ ∀ n A, A∈G → A∈F n :=
  ⟨cofinite,(sourceQ_iff _).mpr cofinite_Q,Q_proper cofinite_Q,
    fun n A => Filter.le_def.mp (Q_contains_cofinite ((sourceQ_iff _).mp (h n))) A⟩

#print axioms question73_source
#print axioms question73_literal_inclusion
end ShelahFilters
