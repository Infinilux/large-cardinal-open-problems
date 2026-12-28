import WAPSquare
import WAPCategorical
import Mathlib.ModelTheory.Skolem

open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Classical Cardinal
namespace HiddenClique
noncomputable section

/-- Transitive and irreflexive actual finite-variable formulas cannot
have an infinite chain in any model of the visible complete theory. -/
theorem no_model_chain (M : Type) [V.Structure M] [M ⊨ V.completeTheory ℕ]
    {n : ℕ} (φ : V.Formula (Fin n ⊕ Fin n))
    (htrans : ∀ x y z : Fin n→M, φ.Realize (Sum.elim x y) → φ.Realize (Sum.elim y z) → φ.Realize (Sum.elim x z))
    (hirr : ∀ x : Fin n→M, ¬φ.Realize (Sum.elim x x)) :
    ¬∃ a : ℕ→Fin n→M, ∀ i j, i < j → φ.Realize (Sum.elim (a i) (a j)) := by
  rintro ⟨a,ha⟩
  have hai : Injective a := by
    intro i j h
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (hirr (a i) (by rw [h]; simpa only [h] using ha i j hij)).elim
    · exact hij
    · exact (hirr (a j) (by simpa only [h] using ha j i hij)).elim
  have : Infinite (Fin n→M) := Infinite.of_injective a hai
  have : Infinite M := by
    apply not_finite_iff_infinite.mp
    intro h
    let : Finite M := h
    exact _root_.not_finite (Fin n→M)
  let s : Set M := ⋃ i : ℕ, range (a i)
  have hsC : s.Countable := Set.countable_iUnion fun i => Set.Finite.countable (Set.finite_range (a i))
  have hL : V.card ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr inferInstance
  obtain ⟨S,hs,hSc⟩ := V.exists_elementarySubstructure_card_eq s (ℵ₀ : Cardinal.{0}) le_rfl
      (by simpa using Cardinal.mk_le_aleph0_iff.mpr hsC) (by simpa using hL)
      (by simp)
  let : Countable S := Cardinal.mk_le_aleph0_iff.mp (by simpa using hSc.le)
  let : S ⊨ V.completeTheory ℕ := (S.subtype.theory_model_iff _).mpr inferInstance
  obtain ⟨g⟩ := countable_models_equiv S ℕ
  let e : ℕ → M := S.subtype ∘ g.symm
  have he (v : Fin n ⊕ Fin n → ℕ) : φ.Realize (e ∘ v) ↔ φ.Realize v :=
    (S.subtype.map_formula φ ((g.symm : ℕ→S) ∘ v)).trans (StrongHomClass.realize_formula g.symm φ)
  have hePair (x y : Fin n → ℕ) : φ.Realize (Sum.elim (e ∘ x) (e ∘ y)) ↔ φ.Realize (Sum.elim x y) := by
    have h : e ∘ Sum.elim x y=Sum.elim (e ∘ x) (e ∘ y) := by funext k; cases k <;> rfl
    rw [←h]; exact he _
  have hT (x y z : Fin n→ℕ) (hxy : φ.Realize (Sum.elim x y)) (hyz : φ.Realize (Sum.elim y z)) :
      φ.Realize (Sum.elim x z) :=
    (hePair x z).mp (htrans _ _ _ ((hePair x y).mpr hxy) ((hePair y z).mpr hyz))
  have hI (x : Fin n→ℕ) : ¬φ.Realize (Sum.elim x x) := fun hx =>
    hirr _ ((hePair x x).mpr hx)
  let b (i : ℕ) (j : Fin n) : ℕ := g ⟨a i j,hs (Set.mem_iUnion.mpr ⟨i,mem_range_self j⟩)⟩
  have hba (i : ℕ) : e ∘ b i=a i := by
    funext j
    change (g.symm (g ⟨a i j,hs (Set.mem_iUnion.mpr ⟨i,mem_range_self j⟩)⟩)).val=a i j
    rw [Language.Equiv.symm_apply_apply]
  exact no_H_chain φ hT hI ⟨b,fun i j hij => (hePair _ _).mp (by rw [hba,hba]; exact ha i j hij)⟩

/-- The first-order strict part of a definable preorder. -/
def strictF {n : ℕ} (φ : V.Formula (Fin n ⊕ Fin n)) : V.Formula (Fin n ⊕ Fin n) :=
  φ ⊓ (φ.relabel Sum.swap).not

theorem strictF_real {M : Type} [V.Structure M] {n : ℕ} (φ : V.Formula (Fin n ⊕ Fin n))
    (x y : Fin n→M) : (strictF φ).Realize (Sum.elim x y) ↔
      φ.Realize (Sum.elim x y) ∧ ¬φ.Realize (Sum.elim y x) := by
  simp only [strictF,Formula.realize_inf,Formula.realize_not,Formula.realize_relabel]
  have h : Sum.elim x y ∘ Sum.swap=Sum.elim y x := by funext k; cases k <;> rfl
  rw [h]

/-- No strict order property: in a genuine model of the complete theory,
no formula defining a transitive relation can have a chain strictly
increasing in its asymmetric part. Reflexivity is not even required. -/
def NoSOP : Prop :=
  ∀ (M : Type) [V.Structure M] [M ⊨ V.completeTheory ℕ]
    (n : ℕ) (φ : V.Formula (Fin n ⊕ Fin n)),
    (∀ x y z : Fin n→M, φ.Realize (Sum.elim x y) → φ.Realize (Sum.elim y z) → φ.Realize (Sum.elim x z)) →
    ¬∃ a : ℕ→Fin n→M, ∀ i j, i < j →
      φ.Realize (Sum.elim (a i) (a j)) ∧ ¬φ.Realize (Sum.elim (a j) (a i))

theorem no_sop : NoSOP := by
  intro M inst hM n φ htrans
  have hT (x y z : Fin n→M) (hxy : (strictF φ).Realize (Sum.elim x y)) (hyz : (strictF φ).Realize (Sum.elim y z)) :
      (strictF φ).Realize (Sum.elim x z) := by
    rw [strictF_real] at hxy hyz ⊢
    exact ⟨htrans _ _ _ hxy.1 hyz.1,fun hz => hxy.2 (htrans _ _ _ hyz.1 hz)⟩
  have hI (x : Fin n→M) : ¬(strictF φ).Realize (Sum.elim x x) := by
    rw [strictF_real]; exact fun h => h.2 h.1
  rintro ⟨a,ha⟩
  exact no_model_chain M (strictF φ) hT hI ⟨a,fun i j hij => (strictF_real _ _ _).mpr (ha i j hij)⟩

/-- Negative answer to Question 4.6 in the author's equivalent formulation:
a countably categorical, uniformly weakly homogeneous finite-relational
structure with neither cofinal homogeneity nor the strict order property. -/
theorem question46 : Nonempty (Finite V.Symbols) ∧ Infinite ℕ ∧ Countable ℕ ∧
    NativeUniformWeak ∧ NativeNotCofinal ∧
    (ℵ₀ : Cardinal.{0}).Categorical (V.completeTheory ℕ) ∧ NoSOP :=
  ⟨⟨inferInstance⟩,inferInstance,inferInstance,native_uniform_weak,native_not_cofinal,omega_categorical,no_sop⟩

#print axioms no_model_chain
#print axioms no_sop
#print axioms question46
end
end HiddenClique
