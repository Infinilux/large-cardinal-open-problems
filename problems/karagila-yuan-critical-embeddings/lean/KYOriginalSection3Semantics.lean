import KYOriginalSection3Statements
import KYOriginal33FiniteSyntax
import KYOriginalUChoiceSyntax

/-! The original first-order statements unpack into the genuine
model-owned V_(κ+1) graph, its critical movement and, independently,
its Tarski elementarity certificate. -/
namespace KYGroundModel.OriginalSection3
open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF InternalSeed ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open CriticalSentenceParts (ordinalAt omegaAt succAt arrowAt criticalMovementAt countablyClosedAt)
open GroundRank (transAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 600000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem realizes_rank_at_successor {n} (κ d : Fin n) (ρ : Fin n → A) :
    realize R (rankAtSuccessor κ d) ρ ↔ HierarchyStage R M (InternalOmega.succ R M (ρ κ)) (ρ d) := by
  have read (x : A) : realize R (succAt κ.succ 0) (extend x ρ) ↔
      x = InternalOmega.succ R M (ρ κ) :=
    InternalOmega.realize_successorAt R M κ.succ 0 (extend x ρ)
  simp only [rankAtSuccessor,realize,read,realize_hierarchyStageAt R M]
  exact ⟨fun ⟨x,e,h⟩ => e ▸ h,fun h => ⟨_,rfl,h⟩⟩

theorem realizes_transitive_any {n} (d : Fin n) (ρ : Fin n → A) :
    realize R (transAt d) ρ ↔ InternalTransitive R (ρ d) := by
  simp only [transAt,InternalTransitive,Axioms.realize_all,Axioms.realize_imp,realize]
  change (∀ y, R y (ρ d) → ∀ x, R x y → R x (ρ d)) ↔
    (∀ x y, R x y → R y (ρ d) → R x (ρ d))
  exact ⟨fun h x y hxy hy => h y hy x hxy,fun h y hy x hxy => h x y hxy hy⟩

theorem realizes_rankCritical {n} (κ Ω d N g : Fin n) (ρ : Fin n → A) :
    realize R (rankCriticalAt κ Ω d N g) ρ ↔
      NativeOrdinal R (ρ κ) ∧
      HierarchyStage R M (InternalOmega.succ R M (ρ κ)) (ρ d) ∧
      InternalTransitive R (ρ N) ∧
      FunctionCode R M (ρ g) (ρ d) (ρ N) ∧
      ((∀ a, R a (ρ κ) → FiniteRowTransfer.Edge R (ρ g) a a) ∧
        ∃ a, NativeOrdinal R a ∧ R (ρ κ) a ∧ FiniteRowTransfer.Edge R (ρ g) (ρ κ) a) ∧
      realize R (TarskiElementarity.elementaryAt Ω d N g) ρ := by
  simp only [rankCriticalAt,realize,realize_nativeOrdinal,realizes_rank_at_successor R M,
    realizes_transitive_any R,realize_arrowAt_any R M,realize_rankGraph_movement R]

#print axioms realizes_rankCritical
end KYGroundModel.OriginalSection3
