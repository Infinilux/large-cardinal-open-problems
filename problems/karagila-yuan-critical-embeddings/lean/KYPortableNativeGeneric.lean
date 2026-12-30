import KYPortableCollapsePrepared
import KYStandardGroundDense

/-! For a countable source, the literal native frame and all ground dense
sets are met by one ordinary generic. This does not convert semantic
consistency into a transitive or externally well-founded model. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 650000

noncomputable section
universe u
variable {A : Type u} [Countable A] (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act : A)
local notation "d" => nativeValues R M Q G I Inc Act
local notation "Laws" => native_code_laws R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨Laws⟩

theorem exists_native_generic_meeting (p₀ : P₀) :
    ∃ F : Set P₀, p₀∈F ∧ GenericOver (obligations B₀) F ∧
      (∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) := by
  let decode (c : A) : Set P₀ := {p | R p.val c}
  let eligible : Set A := {c | ∀ p : P₀, ∃ q≤p, q∈decode c}
  obtain ⟨F,hF,hp,hMeet⟩ := HeadGeneric.head_generic_for_countable_codes p₀ eligible decode (by
    intro c hc p _
    obtain ⟨q,hqp,hq⟩ := hc p
    exact ⟨q,hq,hqp⟩)
  have meet (E : A) (hd : ∀ p : P₀, ∃ q≤p, R q.val E) :
      ∃ q∈F, R q.val E := by
    have he : E∈eligible := hd
    exact hMeet E he
  have hGen : GenericOver (obligations B₀) F :=
    generic_of_internal_dense_meeting R nativeLanguage d M Q (fun p => p.property)
      F hF.nonempty (fun {_ _} hx hxy => hF.upward hx hxy)
      (fun {_ _} hx hy => hF.directed hx hy) meet
  exact ⟨F,hp,hGen,meet⟩

#print axioms exists_native_generic_meeting
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
