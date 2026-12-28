import KYPortableEastonHistoryLocal
import KYPortableOwnedTailGeneric

/-! The actual high-only subpool, defined by literal Separation, is
closed under its own descending histories of every length below its
own κ⁺. No source/target ownership premise is folded into this
internal theorem; use a separate end-model interface for that. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS InternalZF
open InternalSeed (FunctionCode)
open KYGroundModel.UltrapowerSentence (boundedAll)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1400000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "edge₀" => InternalSeed.Edge R M

def HighOnly (p D κ : A) : Prop :=
  ∀ α, R α D → Active R M p α → R κ α

def HighPool (Q T D κ : A) : Prop :=
  ∀ p, R p T ↔ R p Q ∧ HighOnly R M p D κ

def highOnlyAt {n} (p D κ : Fin n) : Formula n :=
  boundedAll D (Axioms.imp (PriorEastonConditions.activeAt p.succ 0) (.mem κ.succ 0))

theorem realize_highOnlyAt {n} (p D κ : Fin n) (ρ : Fin n → A) :
    realize R (highOnlyAt p D κ) ρ ↔ HighOnly R M (ρ p) (ρ D) (ρ κ) := by
  simp only [highOnlyAt,HighOnly,Active,PriorEastonConditions.activeAt,Axioms.realize_imp,
    realize_model_boundedAll R,realize,realize_pairMemAt_any R M]
  rfl

theorem exists_highPool (Q D κ : A) : ∃ T, HighPool R M Q T D κ := by
  obtain ⟨T,hT⟩ := sepExists R M Q
    ⟨2,highOnlyAt 0 1 2,![D,κ],fun p => realize_highOnlyAt R M 0 1 2 _⟩
  exact ⟨T,hT⟩

theorem actual_high_easton_prefix_closed {κ Θ W Q T D Ω C Bit Cuts : A}
    (AC : KYGroundModel.PortableMeasure.NamedChoice R M)
    (pool : Pool R M Q D Ω C Bit Cuts) (highPool : HighPool R M Q T D κ)
    (hΘ : CodedSuccessorCard R M W κ Θ)
    (hCuts : ∀ δ, R δ Cuts →
      R (InternalOmega.zero R M) δ ∧ realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => δ))
    (hStage : ∀ α, R α D →
      CodedInitial R M α ∧ R (InternalOmega.omega R M) α ∧ CodedStrongLimit R M α)
    (hNext : ∀ α, R α D → ∃ L V, FiniteRowTransfer.Edge R C α L ∧
      (∀ L', FiniteRowTransfer.Edge R C α L' → L'=L) ∧ CodedSuccessorCard R M V α L) :
    CodedPrefixClosure R M Θ T := by
  intro a F ha hF hDesc
  have hO := CodedOrdinal.member R M hΘ.2.1.1 ha
  have hFQ : FunctionCode R M F a Q := by
    refine ⟨?_,?_,hF.single⟩
    · intro i hi
      obtain ⟨p,hp,h⟩ := hF.total i hi
      exact ⟨p,((highPool p).1 hp).1,h⟩
    · intro z hz
      obtain ⟨i,p,hi,hp,h⟩ := hF.entries z hz
      exact ⟨i,p,hi,((highPool p).1 hp).1,h⟩
  have hDescQ : CodedDescending R M Q a F := by
    intro i j p q hi hj hij _ _ e e'
    exact hDesc i j p q hi hj hij (history_edge_typed R M hF e).2
      (history_edge_typed R M hF e').2 e e'
  have hEach (i q α : A) (eq : edge₀ F i q) (hα : R α D) (hA : Active R M q α) : R κ α :=
    ((highPool q).1 (history_edge_typed R M hF eq).2).2 α hα hA
  have hAr := easton_history_arithmetic_of_high R M hΘ ha hCuts hStage hNext hEach
  obtain ⟨p,hp,hUnion,hBelow⟩ := easton_history_union_lower_bound R M AC pool hO hFQ hDescQ hAr
  refine ⟨p,(highPool p).2 ⟨hp,?_⟩,?_⟩
  · intro α hα hA
    obtain ⟨i,q,e,hq⟩ := (history_union_active R M hUnion).1 hA
    exact hEach i q α e hα hq
  · intro p' hp' h
    exact hBelow p' ((highPool p').1 hp').1 h

#print axioms exists_highPool
#print axioms actual_high_easton_prefix_closed
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
