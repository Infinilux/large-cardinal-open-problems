import KYPortableActualLiteralFactor

/-! The real target stage tables supply the order factor itself: the
compatible merge and the transported ordinal/bounded-stage facts are
outputs, not additional factor hypotheses. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF KYGroundModel ZFSyntax GroundDischarge FiniteRowTransfer
open PortableCohen (tuple)
open PortableTail InternalSeed
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 1200000

noncomputable section
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S)
variable (J : B → A) (ele : Elementary S R J) (E : EndExtension R S)
variable {D C Cuts κ : B} (src : ActualSource S N D C Cuts κ)
variable (P T k groups indices incidence action : A)
local notation "Q" => J src.Q
local notation "d" => nativeValues R M Q groups indices incidence action
local instance : Preorder (Cond R nativeLanguage d) :=
  codePreorder R nativeLanguage d (native_code_laws R M Q groups indices incidence action)

include ele in
theorem ActualSource.exact_image_order_factor_from_geometry
    (hk : E.map k=κ) (hP : E.map P=src.Q)
    (fix : ∀ x, S x κ → E.map (J x)=x)
    (fixHead : ∀ p, S p src.Q → E.map (J p)=p)
    (cutLift : ∀ δ, S δ Cuts → ∃ d₀, R d₀ (J Cuts) ∧ E.map d₀=δ)
    (tail : HighPool R M Q T (J D) k)
    (hMove : S κ (E.map (J κ))) (inactive : ¬R k (J D))
    (stage : ∀ a L, Edge R (J C) a L → ∃ B₀,
      R (InternalOmega.omega R M) a ∧ CodedInitial R M a ∧
        CodedStrongLimit R M a ∧ CodedSuccessorCard R M B₀ a L)
    (cutsOrdinal : ∀ δ, R δ (J Cuts) → CodedOrdinal R δ) :
    ∃ i : LiteralCond R P × LiteralCond R T ≃o Cond R nativeLanguage d,
      (∀ p t, (i (p,t)).val=union R M p.val t.val) ∧
      ∀ t, R t T → ∀ x, R x t → ∃ a n i δ b, x=tuple R M a n i δ b ∧ ¬ R a k := by
  let ρ : Fin 1 → B := fun _ => κ
  have hOrd : CodedOrdinal R (J κ) :=
    (realize_ordinalAt_internal R M 0 (J ∘ ρ)).1
      ((ele (CriticalSentenceParts.ordinalAt 0) ρ).2
        ((realize_ordinalAt_internal S N 0 ρ).2 src.geometry.kappaInitial.1))
  let σ : Fin 2 → B := ![D,κ]
  have hStages : sub R (J D) (J κ) :=
    (realize_subAt R 0 1 (J ∘ σ)).1 ((ele (subAt 0 1) σ).2
      ((realize_subAt S 0 1 σ).2 src.geometry.below))
  have hkk : R k (J κ) := (E.mem_iff _ _).1 (hk.symm ▸ hMove)
  have pool := image_literal_condition_pool R M S N J ele src.conditions
  have hC := image_literal_graphOn R S N J ele src.geometry.cutoffs
  have hL (_a _L : A) (h : Edge R (J C) _a _L) : CodedOrdinal R _L := by
    obtain ⟨_,_,_,_,h⟩ := stage _a _L h
    exact h.2.1.1
  have merge := pool_compatible_merge R M pool hC hL cutsOrdinal (stagePacks_of_inaccessible_successor R M stage)
  exact ActualSource.exact_image_order_factor R M S N J ele E src P T k groups indices incidence action
    hk hP fix fixHead cutLift tail hOrd hkk hStages inactive merge

#print axioms ActualSource.exact_image_order_factor_from_geometry
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
