import KYOriginalHighClosure
import KYPortableLiteralRegularCutoffs
import KYSyntacticHartogs

/-! Forcing closure for Remark 3.2. Restrict the original Add(α,α)
system to stages strictly above λ, keeping the original literal Easton
support requirement. The restricted forcing has lower bounds for all
internally coded descending histories of length below λ⁺, hence in
particular is λ-closed. This is about forcing conditions, not the
completeness of the support filter or DC in the symmetric quotient. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax GroundHS GroundDischarge
open KYGroundModel.PortableMeasure (NamedChoice)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1100000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "ω₀" => InternalOmega.omega R M
local notation "z₀" => InternalOmega.zero R M
local notation "Bit" => upair R M z₀ (InternalOmega.succ R M z₀)

/-- Every below-lam history is also a below-lam⁺ history. In fact, the
original forcing on stages >lam is closed through the lam stage itself. -/
theorem original_restricted_easton_closed_through {lam Q D L Cuts : A}
    (AC : NamedChoice R M) (hlam : CodedOrdinal R lam)
    (pool : ∀ p, R p Q ↔ AddEastonCondition R M p D Cuts)
    (width : WidthIdentity R D L) (above : ∀ α, R α D → R lam α)
    (cut : ∀ δ, R δ Cuts → R z₀ δ ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => δ))
    (stage : ∀ α, R α D → R z₀ α ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => α) ∧ CodedStrongLimit R M α) :
    ∃ W Θ, CodedSuccessorCard R M W lam Θ ∧ CodedPrefixClosure R M Θ Q := by
  obtain ⟨W,Θ,hΘ⟩ := exists_coded_successor_cardinal R M hlam
  have hPool : Pool R M Q D (single R M z₀) L Bit Cuts :=
    fun p => (pool p).trans (condition_iff_add R M p D L Cuts width).symm
  have hHigh : HighPool R M Q Q D lam :=
    fun p => ⟨fun hp => ⟨hp,fun α hα _ => above α hα⟩,And.left⟩
  exact ⟨W,Θ,hΘ,original_high_easton_prefix_closed R M AC hPool hHigh hΘ width cut stage⟩

theorem original_restricted_easton_closed {lam Q D L Cuts : A}
    (AC : NamedChoice R M) (hlam : CodedOrdinal R lam)
    (pool : ∀ p, R p Q ↔ AddEastonCondition R M p D Cuts)
    (width : WidthIdentity R D L) (above : ∀ α, R α D → R lam α)
    (cut : ∀ δ, R δ Cuts → R z₀ δ ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => δ))
    (stage : ∀ α, R α D → R z₀ α ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => α) ∧ CodedStrongLimit R M α) :
    CodedPrefixClosure R M lam Q := by
  obtain ⟨W,Θ,hΘ,hClose⟩ := original_restricted_easton_closed_through R M AC hlam pool width above cut stage
  intro a F ha hF hDesc
  exact hClose a F (hΘ.2.1.1.1 a lam ha hΘ.2.2.1) hF hDesc

/-- Build the restricted set of active stages and the actual closed
condition pool by the model's Separation. Use the usual regular cuts
and literal inaccessible-stage predicate of the original construction. -/
theorem exists_original_restricted_easton_closed {lam D₀ Cuts κ : A}
    (AC : NamedChoice R M) (hlam : CodedOrdinal R lam)
    (hCuts : ExactRegularCutoffs R M ω₀ κ Cuts)
    (hD : ∀ α, R α D₀ →
      realize R (PriorEastonStages.activeAt (1 : Fin 2) 0) (![α,ω₀] : Fin 2 → A)) :
    ∃ D Q L W Θ, (∀ α, R α D ↔ R α D₀ ∧ R lam α) ∧
      WidthIdentity R D L ∧ FiniteRowTransfer.GraphOn R D L ∧
      (∀ p, R p Q ↔ AddEastonCondition R M p D Cuts) ∧
      CodedSuccessorCard R M W lam Θ ∧ CodedPrefixClosure R M Θ Q := by
  obtain ⟨D,hStageRead⟩ := sepExists R M D₀
    (⟨1,.mem 1 0,fun _ => lam,fun _ => Iff.rfl⟩ : Def R (R lam))
  obtain ⟨Q,L,hWidth,hGraph,hQ⟩ := exists_original_condition_pool R M D Cuts
  have cut (δ : A) (hδ : R δ Cuts) : R z₀ δ ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => δ) :=
    ⟨hCuts.nonzero R M hδ,(realize_literalRegular R M 0 _).2 ((hCuts δ).1 hδ).2.2⟩
  have stage (α : A) (hα : R α D) : R z₀ α ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => α) ∧ CodedStrongLimit R M α := by
    have active := hD α ((hStageRead α).1 hα).1
    obtain ⟨hω,hInitial,hStrong⟩ := literal_active_geometry R M active
    have hRegular : LiteralRegular R M α :=
      (realize_literalRegular R M 0 (![α,ω₀] : Fin 2 → A)).1 active.1.2.1
    exact ⟨hInitial.1.1 _ _ (InternalOmega.omega_inductive R M).1 hω,
      (realize_literalRegular R M 0 _).2 hRegular,hStrong⟩
  obtain ⟨W,Θ,hΘ,hClosed⟩ := original_restricted_easton_closed_through R M AC hlam hQ hWidth
    (fun α hα => ((hStageRead α).1 hα).2) cut stage
  exact ⟨D,Q,L,W,Θ,hStageRead,hWidth,hGraph,hQ,hΘ,hClosed⟩

include M in
/-- Cutting away stages at and below lam does not spoil the strict
cofinality used by the independent negative argument. -/
theorem restricted_stage_set_cofinal {lam κ D₀ D : A}
    (hκ : CodedOrdinal R κ) (hlam : R lam κ)
    (oldBelow : ∀ a, R a D₀ → R a κ)
    (oldCofinal : ∀ b, R b κ → ∃ a, R a D₀ ∧ R b a)
    (read : ∀ a, R a D ↔ R a D₀ ∧ R lam a) :
    (∀ a, R a D → R a κ) ∧ (∀ b, R b κ → ∃ a, R a D ∧ R b a) := by
  refine ⟨fun a ha => oldBelow a ((read a).1 ha).1,?_⟩
  intro b hb
  rcases hκ.2 b lam hb hlam with eq|lt|lt
  · obtain ⟨a,ha,hl⟩ := oldCofinal lam hlam
    exact ⟨a,(read a).2 ⟨ha,hl⟩,eq.symm ▸ hl⟩
  · obtain ⟨a,ha,hl⟩ := oldCofinal lam hlam
    have ord := CodedOrdinal.member R M hκ (oldBelow a ha)
    exact ⟨a,(read a).2 ⟨ha,hl⟩,ord.1 _ _ lt hl⟩
  · obtain ⟨a,ha,hba⟩ := oldCofinal b hb
    have ord := CodedOrdinal.member R M hκ (oldBelow a ha)
    exact ⟨a,(read a).2 ⟨ha,ord.1 _ _ lt hba⟩,hba⟩

#print axioms restricted_stage_set_cofinal
#print axioms original_restricted_easton_closed_through
#print axioms original_restricted_easton_closed
#print axioms exists_original_restricted_easton_closed
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
