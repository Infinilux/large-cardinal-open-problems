import KYPriorEastonPresentation
import KYPriorEastonLiteralAction
import KYPriorEastonTruthContext

set_option maxHeartbeats 480000
set_option Elab.async false
set_option linter.style.haveILetI false

/-! Concrete no-choice endpoint for the same native prior-head W, from only
the supplied ordinary prior generic and an actual active stage. -/
namespace KYGroundModel.PriorEastonPresentation
open KYForcingNames GroundDischarge
open PriorEastonForcingCodes PriorEastonGroup PriorEastonGroupAction
open PriorEastonFamilyAdmission PriorEastonTruthContext
universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable (S : System C M) (X : PosetPool S)
local notation "T" => GroundType C

theorem native_noChoice (a α : T) (ha : a.val∈S.A.val)
    (hLα : ZFSet.pair a.val α.val∈S.L.val)
    (F : Set (Typed X.Q.val)) (gF : ExternalF C X.Q F) :
    letI := actualMulAction S X
    ∃ p₀ : Typed X.Q.val, code p₀=∅ ∧
      InW (codeGround C X.Q).arena (Generated (chain S)) F
        (Name.val F (familyName C M p₀ a α S.Ω)) ∧
      ¬ ∃ z, InW (codeGround C X.Q).arena (Generated (chain S)) F z ∧
        KYRankGraph.ChoiceFor (Name.val F (familyName C M p₀ a α S.Ω)) z := by
  letI := actualMulAction S X
  exact actual_noChoice_native_top C M S.exactOmega S.ordinal S.stages X.exactPool
    (exactLiteralAction S X) (chain S) (chain_antitone S) S.B
    (by
      intro z
      constructor
      · intro h
        obtain ⟨g,hg⟩ := groupCode_surjective S h
        exact ⟨g,Subtype.ext hg⟩
      · rintro ⟨g,rfl⟩
        exact groupCode_mem S g)
    (chain_iff_fixes S) a α ha hLα F gF

#print axioms native_noChoice


open KYGroundModel.ForcingTransfer (Presentation)

theorem same_native_ground :
    letI := actualMulAction S X
    ∀ A : Presentation (Typed X.Q.val) (group S),
      A.carrier=C.ground → A.enc=code (Q:=X.Q.val) → A.codeGround=codeGround C X.Q := by
  letI := actualMulAction S X
  intro A hA encA
  cases A with
  | mk enc inj carrier tr model chain ctx =>
    change carrier=C.ground at hA
    change enc=code (Q:=X.Q.val) at encA
    subst carrier
    subst enc
    rfl

theorem paired_source_noChoice
    (a α : T) (ha : a.val∈S.A.val)
    (hLα : ZFSet.pair a.val α.val∈S.L.val)
    (F : Set (Typed X.Q.val)) (gF : ExternalF C X.Q F) :
    letI := actualMulAction S X
    ∀ A : Presentation (Typed X.Q.val) (group S),
    A.carrier=C.ground → A.enc=code (Q:=X.Q.val) → A.chain=chain S →
    ∃ p₀ : Typed X.Q.val, code p₀=∅ ∧
      InW A.codeGround.arena (Generated A.chain) F (Name.val F (familyName C M p₀ a α S.Ω)) ∧
      ¬ ∃ z, InW A.codeGround.arena (Generated A.chain) F z ∧
        KYRankGraph.ChoiceFor (Name.val F (familyName C M p₀ a α S.Ω)) z := by
  letI := actualMulAction S X
  intro A hA encA chainA
  rw [same_native_ground S X A hA encA,chainA]
  exact native_noChoice S X a α ha hLα F gF

#print axioms paired_source_noChoice

end KYGroundModel.PriorEastonPresentation
