import KimRank
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.ModelTheory.Ultraproducts

open FirstOrder Filter KimTreeInstability
namespace KimStableLeastElement
noncomputable section
open scoped Classical
variable {L L0 : Language} {I : Type} [L.Structure I]
variable {M : Type} [L0.Structure M] [Nonempty M]
variable {p k d : ℕ}

theorem transfer_finite_negatives {A : Type} (u : Ultrafilter A)
    (φ : L0.Formula (Fin p ⊕ ParamTuple k d)) (a : I → Fin d → M)
    (Y : Set (Fin k → I)) :
    let N := (u : Filter A).Product (fun _ => M)
    let _ : (q : A) → L0.Structure M := fun _ => inferInstance
    let _ : L0.Structure N := inferInstanceAs (L0.Structure ((u : Filter A).Product (fun _ => M)))
    FinConsistent φ (fun i t => ((fun _ : A => a i t) : N)) Y → FinConsistent φ a Y := by
  intro N sN sN'
  let _ : (q : A) → Nonempty M := fun _ => inferInstance
  intro hY F
  obtain ⟨bN,hbN⟩ := hY F
  let repr : Fin p → A → M := fun j => (Quotient.exists_rep (bN j)).choose
  have hrepr (j : Fin p) : (repr j : N) = bN j :=
    (Quotient.exists_rep (bN j)).choose_spec
  have hAll : ∀ᶠ q : A in (u : Filter A), ∀ y ∈ F,
      φ.Realize (Valuation a (fun j => repr j q) y.val) := by
    apply (eventually_all_finset F).mpr
    intro y hy
    let v : Fin p ⊕ ParamTuple k d → A → M :=
      Sum.elim repr (fun z _ => a (y.val z.1) z.2)
    have hv : (fun i => (v i : N)) =
        Valuation (fun i t => ((fun _ : A => a i t) : N)) bN y.val := by
      funext i
      cases i with
      | inl j => exact hrepr j
      | inr j => rfl
    have hh : φ.Realize (fun i => (v i : N)) := hv.symm ▸ hbN y hy
    have h := (Language.Ultraproduct.realize_formula_cast
      (u := u) (M := fun _ => M) φ v).mp hh
    apply h.mono
    intro q hq
    have he : (fun i => v i q) = Valuation a (fun j => repr j q) y.val := by
      funext i
      cases i <;> rfl
    rwa [← he]
  obtain ⟨q,hq⟩ := hAll.exists
  exact ⟨fun j => repr j q,hq⟩

/-- Finite positive consistency is enough: an actual model of T with a
realization of all positives is provided by an ultrapower, and no negative
inconsistency is lost. -/
theorem rank_in_model_of_T (T : L0.Theory) [M ⊨ T]
    (φ : L0.Formula (Fin p ⊕ ParamTuple k d)) (a : I → Fin d → M)
    (ha : Indiscernible (L := L) (L0 := L0) a)
    (X Y : Set (Fin k → I)) (hc : CofinalCore (L := L) X) (hcov : CoveredTypes (L := L) X Y)
    (hX : FinConsistent φ a X) (hY : ¬FinConsistent φ a Y) :
    ∃ N : T.ModelType, ∀ n, TreeRank (sem (M := N) φ) n Set.univ := by
  let u : Ultrafilter (Finset (↥X)) := Ultrafilter.of atTop
  let _ : (q : Finset (↥X)) → L0.Structure M := fun _ => inferInstance
  let _ : (q : Finset (↥X)) → Nonempty M := fun _ => inferInstance
  let N := (u : Filter (Finset (↥X))).Product (fun _ => M)
  let _ : L0.Structure N := inferInstanceAs (L0.Structure
    ((u : Filter (Finset (↥X))).Product (fun _ => M)))
  let _ : Nonempty N := inferInstanceAs (Nonempty
    ((u : Filter (Finset (↥X))).Product (fun _ => M)))
  let diag : M → N := fun m => (fun _ : Finset (↥X) => m)
  have htN : N ⊨ T := ⟨fun σ hσ => (Language.Ultraproduct.sentence_realize (u := u) (M := fun _ => M) σ).mpr
    (Eventually.of_forall fun _ => Language.Theory.realize_sentence_of_mem T hσ)⟩
  have hd (A : Type) (ψ : L0.Formula A) (v : A → M) :
      ψ.Realize (diag ∘ v) ↔ ψ.Realize v := by
    have he := Language.Ultraproduct.realize_formula_cast
      (u := u) (M := fun _ => M) ψ (fun i _ => v i)
    exact he.trans eventually_const
  let a' : I → Fin d → N := fun i t => diag (a i t)
  have ha' : Indiscernible (L := L) (L0 := L0) a' := by
    intro A _ s t hst ψ
    exact (hd (A × Fin d) ψ (fun z => a (s z.1) z.2)).trans
      ((ha A s t hst ψ).trans (hd (A × Fin d) ψ (fun z => a (t z.1) z.2)).symm)
  let bF : Finset (↥X) → Fin p → M := fun F => (hX F).choose
  let b' : Fin p → N := fun j => (fun F => bF F j)
  have hb' : ∀ s ∈ X, sem φ b' (params a' s) := by
    intro x hx
    let v : Fin p ⊕ ParamTuple k d → Finset (↥X) → M :=
      Sum.elim (fun j F => bF F j) (fun z _ => a (x z.1) z.2)
    have hv : (fun i => (v i : N)) = Sum.elim b' (params a' x) := by
      funext i
      cases i <;> rfl
    change φ.Realize (Sum.elim b' (params a' x))
    rw [← hv]
    apply (Language.Ultraproduct.realize_formula_cast
      (u := u) (M := fun _ => M) φ v).mpr
    have hcone : ∀ᶠ F : Finset (↥X) in (u : Filter _), (⟨x,hx⟩ : ↥X) ∈ F :=
      Eventually.filter_mono (Ultrafilter.of_le atTop)
        (eventually_atTop.mpr ⟨{⟨x,hx⟩},fun F hF => hF (Finset.mem_singleton_self _)⟩)
    apply hcone.mono
    intro F hF
    have hr := (hX F).choose_spec ⟨x,hx⟩ hF
    have he : (fun i => v i F) = Valuation a (bF F) x := by
      funext i
      cases i <;> rfl
    rwa [he]
  have hy' : ¬FinConsistent φ a' Y := fun h => hY (transfer_finite_negatives u φ a Y h)
  let model : T.ModelType := Language.Theory.ModelType.of T N
  refine ⟨model, ?_⟩
  exact bad_configuration_unbounded_rank φ a' ha' X Y hc hcov b' hb' hy'

#print axioms rank_in_model_of_T
end
end KimStableLeastElement
