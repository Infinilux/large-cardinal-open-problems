import KYRemark32Sentence
import KYOriginalRankPureWrapper
import KYRemark32DCEndpoint

/-! The open formula at a specified short-support floor places short dependent choice and failure of
measure-choice at the very same rank-critical witness. -/
namespace KYGroundModel
open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF InternalSeed ZFSyntax OriginalSection3
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1400000

private def liftVar (i : Fin 2) : Fin 3 := i.succ

def remark32At : Formula 3 :=
  ((CriticalSentenceParts.omegaAt (1 : Fin 3)).and (.mem 1 0)).and
    ((Formula.mem 0 2).and ((dcBelowAt 0).and
      ((GroundOrbit.relabel liftVar (someRankCriticalAt (1 : Fin 2) 0)).and
        (.not (GroundOrbit.relabel liftVar (someMeasureWithChoiceAt (1 : Fin 2)))))))

theorem remark32At_closure : Formula.ex (.ex (.ex remark32At)) = remark32Sentence := rfl

universe u
variable {A : Type u} {R : A → A → Prop} {M : WModelOfZF R} {κ lam : A}
local notation "ω" => InternalOmega.omega R M

theorem NativeRankLift.pureRemark32At (L : NativeRankLift R M κ) (compare : L.LiteralCompare)
    (w : R ω lam) (small : R lam κ)
    (dc : realize R (dcBelowAt (0 : Fin 1)) (fun _ => lam))
    (neg : ¬ realize R (someMeasureWithChoiceAt (1 : Fin 2)) ![ω,κ]) :
    realize R remark32At ![lam,ω,κ] := by
  let η : Fin 3 → A := ![lam,ω,κ]
  have hs (j : Fin 2) : η (liftVar j) = (![ω,κ] : Fin 2 → A) j := by
    fin_cases j <;> rfl
  have env : η ∘ liftVar = (![ω,κ] : Fin 2 → A) := funext hs
  have crit : realize R (GroundOrbit.relabel liftVar (someRankCriticalAt (1 : Fin 2) 0)) η := by
    rw [GroundOrbit.realize_relabel,env]
    exact L.pureCritical compare
  have no : ¬ realize R (GroundOrbit.relabel liftVar (someMeasureWithChoiceAt (1 : Fin 2))) η := by
    rw [GroundOrbit.realize_relabel,env]
    exact neg
  have dc' : realize R (dcBelowAt (0 : Fin 3)) η := by
    exact (realize_dcBelowAt R M 0 η).2 ((realize_dcBelowAt R M 0 _).1 dc)
  have hΩ : realize R (CriticalSentenceParts.omegaAt (1 : Fin 3)) η :=
    (realize_omegaAt_internal R M 1 η).2 rfl
  exact ⟨⟨hΩ,w⟩,small,dc',crit,no⟩

#print axioms NativeRankLift.pureRemark32At
end KYGroundModel
