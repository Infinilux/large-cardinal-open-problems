import KYPriorEastonTruthContext
import KYPriorEastonLiteralAction
import KYPriorEastonPresentation

/-! The genuine prior-ground native head uses its actual sparse group for
both the ZF symmetric model and the same-model no-choice result. -/
namespace KYGroundModel.PriorEastonPresentation
open KYForcingNames GroundDischarge GroundHS GroundForcing
open PriorEastonForcingCodes PriorEastonGroup PriorEastonGroupAction
open PriorEastonTruthContext PriorEastonFamilyAdmission
open KYGroundModel.ForcingTransfer (Presentation)
universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable (S : System C M) (X : PosetPool S)

set_option maxHeartbeats 600000 in
set_option linter.style.haveILetI false in
theorem native_prior_W_no_local_choice
    (F : Set (Typed X.Q.val)) (gF : ExternalF C X.Q F)
    (a α : GroundType C) (ha : a.val∈S.A.val)
    (hLα : ZFSet.pair a.val α.val∈S.L.val) :
    letI := actualMulAction S X
    ∃ A : Presentation (Typed X.Q.val) (group S),
      A.carrier=C.ground ∧ A.enc=code (Q:=X.Q.val) ∧ A.chain=chain S ∧
      ZFSyntax.WModelOfZF (WMem (V:=A.codeGround.arena) (S:=Generated A.chain) (F:=F)) ∧
      ∃ p₀ : Typed X.Q.val, code p₀=∅ ∧
        InW A.codeGround.arena (Generated A.chain) F
          (Name.val F (familyName C M p₀ a α S.Ω)) ∧
        ¬ ∃ z, InW A.codeGround.arena (Generated A.chain) F z ∧
          KYRankGraph.ChoiceFor (Name.val F (familyName C M p₀ a α S.Ω)) z := by
  letI := actualMulAction S X
  obtain ⟨A,hCA,henc,hchain,_,hZF⟩ := native_prior_W S X F gF
  have hCG : A.codeGround = codeGround C X.Q := by
    unfold Presentation.codeGround codeGround
    generalize ht : A.transitive = tr
    generalize hi : A.injective = inj
    congr
  let act := exactLiteralAction S X
  have heG (z : GroundType C) :
      z.val∈S.B.val ↔ ∃ g : group S, act.codeOf g=z := by
    constructor
    · intro hz
      obtain ⟨g,hg⟩ := groupCode_surjective S hz
      exact ⟨g,Subtype.ext hg⟩
    · rintro ⟨g,hg⟩
      exact congrArg Subtype.val hg ▸ groupCode_mem S g
  obtain ⟨p₀,hEmpty,hMem,hNo⟩ := actual_noChoice_native_top C M S.exactOmega S.ordinal
    S.stages X.exactPool act (chain S) (chain_antitone S) S.B heG
      (chain_iff_fixes S) a α ha hLα F gF
  exact ⟨A,hCA,henc,hchain,hZF,p₀,hEmpty,
    by rw [hCG,hchain]; exact hMem,
    by rw [hCG,hchain]; exact hNo⟩

#print axioms native_prior_W_no_local_choice
end KYGroundModel.PriorEastonPresentation
