import KYPortableCheckHS
import KYPortableSelectorOrbitModel

set_option Elab.async false
set_option maxHeartbeats 1750000

/-! The actual arbitrary-model check names in the same symmetric
term quotient as KY §5. No interpretation by external set recursion. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundNameAction
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act top : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z₀])) :=
  ⟨native_code_laws R M Q G I Inc Act⟩

def literalCheck (ht : R top Q) (i : A) (hi : R i I)
    (hg : ∀ g, R g G → PortableMove.CondMove R M Act g top top) (x : A) : A₀ := by
  let y := Classical.choose (exists_check R M top x)
  have hy : Check R top x y := Classical.choose_spec (exists_check R M top x)
  exact ⟨y,(realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend y d)).mpr
    (check_closedHS R M (z:=z₀) hy ht hi hg)⟩

theorem literalCheck_exact (ht : R top Q) (i : A) (hi : R i I)
    (hg : ∀ g, R g G → PortableMove.CondMove R M Act g top top) (x : A) :
    Check R top x (literalCheck R M Q G I Inc Act top ht i hi hg x).val :=
  Classical.choose_spec (exists_check R M top x)

theorem literalCheck_eval_members (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
    (i : A) (hi : R i I) (hg : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (x : A) (v : GenericModel B₀ F hF) :
    genericMem B₀ F hF v (classOf B₀ F hF (literalCheck R M Q G I Inc Act top ht i hi hg x)) ↔
      ∃ b, R b x ∧ v=classOf B₀ F hF (literalCheck R M Q G I Inc Act top ht i hi hg b) := by
  let ck := literalCheck R M Q G I Inc Act top ht i hi hg
  have hc := literalCheck_exact R M Q G I Inc Act top ht i hi hg
  have childHS (y : A) (hy : R (pair R M top y) (ck x).val) :
      realize R nativeLanguage.hs (extend y d) :=
    native_HSCode_child R M Q G I Inc Act (ck x) y ⟨top,ht,hy⟩
  change genericMem B₀ F hF v (classOf B₀ F hF (ck x)) ↔ _
  refine (top_root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,z₀] (ck x) top ht htop
    (fun q y h => ((check_entry_pair R M (hc x) q y).mp h).1) childHS F hF meet v).trans ?_
  constructor
  · rintro ⟨y,hy,hv⟩
    obtain ⟨_,b,hb,he⟩ := (check_entry_pair R M (hc x) top y.val).mp hy
    have eq : y=ck b := Subtype.ext (check_unique R M he (hc b))
    exact ⟨b,hb,hv.trans (congrArg (classOf B₀ F hF) eq)⟩
  · rintro ⟨b,hb,hv⟩
    exact ⟨ck b,(check_entry_pair R M (hc x) top (ck b).val).mpr ⟨rfl,b,hb,hc b⟩,hv⟩

#print axioms literalCheck_eval_members
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
