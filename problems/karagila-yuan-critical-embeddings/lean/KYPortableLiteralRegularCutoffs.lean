import KYPortableLiteralStageTables
import KYPortableMeasuredRegular

/-! The actual Easton cutoffs are exactly the regular ordinals from
the internal ω through κ, using the source model's own cofinal graphs. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel GroundDischarge GroundHS ZFSyntax
open PriorEastonStages (regularAt cutoffAt activeAt inaccessibleAt cardAt strongLimitAt)
open KYGroundModel.PortableMeasure (Graph realize_arrow)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 230000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def LiteralRegular (B : A) : Prop :=
  CodedInitial R M B ∧ ∀ α, R α B → ¬ ∃ F, Graph R M F α B ∧
    ∀ i, R i B → ∃ j b, R j α ∧ R b B ∧ ordEdge R M F j b ∧ (R i b ∨ i=b)

theorem realize_literalRegular {n} (b : Fin n) (ρ : Fin n → A) :
    realize R (regularAt b) ρ ↔ LiteralRegular R M (ρ b) := by
  simp only [regularAt,LiteralRegular,realize,realize_cardAt_internal R M,realize_model_boundedAll R,
    realize_arrow R M,realize_cofinal_graph R M]
  rfl

def ExactRegularCutoffs (Ω K Cuts : A) : Prop :=
  ∀ δ, R δ Cuts ↔ (R δ K ∨ δ=K) ∧ (Ω=δ ∨ R Ω δ) ∧ LiteralRegular R M δ

theorem realize_literalCutoff {n} (Ω δ : Fin n) (ρ : Fin n → A) :
    realize R (cutoffAt Ω δ) ρ ↔
      (ρ Ω=ρ δ ∨ R (ρ Ω) (ρ δ)) ∧ LiteralRegular R M (ρ δ) := by
  rw [cutoffAt,realize,Axioms.realize_disj]
  exact Iff.rfl.and (realize_literalRegular R M δ ρ)

theorem exists_literal_regular_cutoffs (Ω K : A) : ∃ Cuts, ExactRegularCutoffs R M Ω K Cuts := by
  let B := InternalOmega.succ R M K
  let ψ : Def R (fun δ => (Ω=δ ∨ R Ω δ) ∧ LiteralRegular R M δ) :=
    ⟨1,cutoffAt 1 0,fun _ => Ω,fun δ =>
      realize_literalCutoff R M 1 0 (extend δ (fun _ => Ω))⟩
  let Cuts := sep R M B ψ
  refine ⟨Cuts,?_⟩
  intro δ
  have read : R δ Cuts ↔ R δ B ∧ (Ω=δ ∨ R Ω δ) ∧ LiteralRegular R M δ :=
    mem_sep R M B ψ δ
  have bound : R δ B ↔ R δ K ∨ δ=K := (InternalOmega.mem_succ R M K δ).trans or_comm
  exact read.trans (bound.and Iff.rfl)

theorem ExactRegularCutoffs.ordinal {Ω K Cuts δ : A}
    (hc : ExactRegularCutoffs R M Ω K Cuts) (hδ : R δ Cuts) : CodedOrdinal R δ :=
  ((hc δ).1 hδ).2.2.1.1

theorem ExactRegularCutoffs.nonzero {K Cuts δ : A}
    (hc : ExactRegularCutoffs R M (InternalOmega.omega R M) K Cuts) (hδ : R δ Cuts) :
    R (InternalOmega.zero R M) δ := by
  have hz := (InternalOmega.omega_inductive R M).1
  rcases ((hc δ).1 hδ).2.1 with h|h
  · exact h ▸ hz
  · exact (hc.ordinal R M hδ).1 _ _ hz h

theorem ExactRegularCutoffs.contains_kappa {Ω K Cuts : A}
    (hc : ExactRegularCutoffs R M Ω K Cuts)
    (hK : realize R (inaccessibleAt 0 1) (![Ω,K] : Fin 2 → A)) : R K Cuts :=
  (hc K).2 ⟨.inr rfl,.inr hK.1,(realize_literalRegular R M 1 (![Ω,K] : Fin 2 → A)).1 hK.2.1⟩

theorem literal_active_geometry {Ω a : A}
    (h : realize R (activeAt 1 0) (![a,Ω] : Fin 2 → A)) :
    R Ω a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a := by
  have hI : realize R (cardAt 0) (![a,Ω] : Fin 2 → A) := h.1.2.1.1
  have hL : realize R (strongLimitAt 0) (![a,Ω] : Fin 2 → A) := h.1.2.2
  exact ⟨h.1.1,(realize_cardAt_internal R M 0 (![a,Ω] : Fin 2 → A)).1 hI,
    strongLimit_of_formula R M 0 (![a,Ω] : Fin 2 → A) hL⟩

#print axioms exists_literal_regular_cutoffs
#print axioms literal_active_geometry
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

