import KYOriginal33MinimumCondition
import KYOriginalExactSystem

/-! Each internal β below an original active stage is the minimum
of one actual Cohen row in the same finite-support symmetric model. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalOmega
open KYGroundModel ZFSyntax
open PortableCohen PortableCohen.Original31 PortableMove PortableCheck
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => zero R M
local notation "z₁" => succ R M z₀
local notation "entry" => PortableCohen.tuple R M

variable {D Cuts : A} (Y : ExactSystem R M D Cuts)
local notation "d" => nativeValues R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
local notation "P" => Cond R nativeLanguage d
local notation "Af" => HSCode R nativeLanguage d
local notation "BP" => codeFrame R nativeLanguage d (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Preorder P := codePreorder R nativeLanguage d (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Y.action.Q (canonicalTags R M) ![Y.action.G,Y.I,Y.Inc,Y.action.Act,z₀])) :=
  ⟨native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act⟩
local notation "orb" => Y.orbit R M
local notation "rs" => Y.emptySupport R M
local notation "ActS" => Y.action.stageActions R M Y.keyRead Y.supportRead Y.incidenceRead orb
local notation "ck" => literalCheck R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀ (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed
local notation "rows" => singleRow R M Y.action.Q D Y.action.G Y.I Y.Inc Y.action.Act z₀ z₀ z₁ ActS

theorem ExactSystem.actual_row_members
    (F : Set P) (f : GenericOver (obligations BP) F)
    (meet : ∀ E : A, (∀ p : P, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (a : A) (ha : R a D) (ξ : {i : A // R i a}) (v : GenericModel BP F f) :
    let val := classOf BP F f
    genericMem BP F f v (val (rows a ha ξ)) ↔
      ∃ b, R b a ∧ (∃ p∈F, R (entry a z₀ ξ.val b z₁) p.val) ∧ v=val (ck b) := by
  dsimp only
  let val := classOf BP F f
  let row : Af := rows a ha ξ
  have rowName : RowName R M Y.action.Q a z₀ a z₀ ξ.val z₁ row.val :=
    singleRow_exact R M Y.action.Q D Y.action.G Y.I Y.Inc Y.action.Act z₀ z₀ z₁ ActS a ha ξ
  have check := literalCheck_exact R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀ (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed
  have childHS (p : P) (y : A) (h : R (pair R M p.val y) row.val) :
      realize R nativeLanguage.hs (extend y d) :=
    native_HSCode_child R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act row y ⟨p.val,p.property,h⟩
  change genericMem BP F f v (classOf BP F f row) ↔ _
  refine (root_eval_atomic_ground R M nativeHSGuard Y.action.Q (canonicalTags R M)
    ![Y.action.G,Y.I,Y.Inc,Y.action.Act,z₀] row childHS F f meet v).trans ?_
  constructor
  · rintro ⟨p,hp,y,hy,hv⟩
    obtain ⟨_,b,hb,hbit,hcode⟩ := (row_entry R M rowName p.val y.val).1 hy
    have ey : y=ck b := Subtype.ext (check_unique R M hcode (check b))
    exact ⟨b,hb,⟨p,hp,hbit⟩,hv.trans (congrArg val ey)⟩
  · rintro ⟨b,hb,⟨p,hp,hbit⟩,hv⟩
    exact ⟨p,hp,ck b,(row_entry R M rowName p.val (ck b).val).2
      ⟨p.property,b,hb,hbit,check b⟩,hv⟩
#print axioms ExactSystem.actual_row_members
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
