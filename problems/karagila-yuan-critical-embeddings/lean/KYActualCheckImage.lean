import KYGroundCheckNames
import KYActualSymmetricModels

/-! The same lifted name map sends every literal ground check name to
the check name of the collapsed ultrapower image. -/
namespace KYGroundModel.ForcingTransfer.Transport

open GroundDischarge GroundCheck KYForcingNames
open KaragilaYuan.InternalLos

universe u v w
variable {P Q : Type u} {G : Type v} {K : Type w}
variable [Preorder P] [Preorder Q] [Group G] [Group K] [MulAction G P] [MulAction K Q]
variable {A : Presentation P G} {B : Presentation Q K}

def checkRootCoding (A : Presentation P G) : RootCoding A.codeGround :=
  CanonicalDecoder.rootCoding A.enc A.injective A.carrier A.transitive
    A.context.poset.conditions.val A.context.poset.conditions.property A.context.poset.complete

theorem nameImage_check_literal (T : Transport A B) (p : P) (q : Q)
    (hq : T.map (A.condition p) = B.condition q) (x : A.Object) :
    T.nameImage (Name.check p x.val) = Name.check q (T.map x).val := by
  let a : A.Object := ⟨checkCode (A.condition p).val x.val,
    checkCode_ground A.codeGround A.model (A.condition p) x⟩
  have hs := (realize_checkCodeFormula A.codeGround A.model (A.condition p) x a).2 rfl
  have ht := (T.elementary checkCodeFormula (vec3 a x (A.condition p))).mp hs
  rw [show (T.map ∘ vec3 a x (A.condition p)) =
        vec3 (T.map a) (T.map x) (T.map (A.condition p)) from map_vec3 _ _ _ _, hq] at ht
  have e := (realize_checkCodeFormula B.codeGround B.model (B.condition q) (T.map x) (T.map a)).1 ht
  have ha : CanonicalDecoder.decode A.enc A.injective a.val = some (Name.check p x.val) :=
    checkCode_decodes A.codeGround A.model (checkRootCoding A) p x
  have hb : CanonicalDecoder.decode B.enc B.injective (T.map a).val =
      some (Name.check q (T.map x).val) := by
    rw [e]
    exact checkCode_decodes B.codeGround B.model (checkRootCoding B) q (T.map x)
  exact Option.some.inj ((T.nameImage_decode a _ ha).symm.trans hb)

end KYGroundModel.ForcingTransfer.Transport

namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
open Cardinal Filter Set KYGroundModel KYGroundModel.GroundDischarge
open KYGroundModel.ForcingTransfer KYForcingNames
open KaragilaYuan.GroundUltrapower
open GroundConditions GroundRows LiftedFactorization RowActionTables ActionPresentation
open scoped Classical

noncomputable section
universe u
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ)
variable (hc : CompleteBelow U κ)
variable (tails : ContainsTails U) (normal : PressingDown U)
variable (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
variable (i₀ : κ.ord.ToType)

local notation "P" => GroundCondition κ
local notation "R" => TypedHigh U
local notation "A" => actualSource (κ := κ)
local notation "B" => actualProduct U hκ hc tails normal nonnull i₀
local notation "T" => actualProductTransport U hκ hc tails normal nonnull i₀
local notation "Qtop" => (sourceTop (κ := κ),typedHighTop U)

theorem actual_nameImage_check (x : ZFSet.{u}) :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    (T).nameImage (Name.check sourceTop x) =
      Name.check Qtop (groundCollapse U hκ hc (Germ.const x)) := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  have he : (T).map ((A).condition sourceTop) = (B).condition Qtop :=
    Subtype.ext (actualProduct_factorCode U hκ hc tails normal nonnull i₀ sourceTop)
  exact (T).nameImage_check_literal _ _ he ⟨x,Set.mem_univ _⟩

theorem source_check_pool (x : ZFSet.{u}) : Name.check sourceTop x ∈ (A).Pool := by
  refine ⟨?_,UniformSupportChoice.ActualNameBridge.check_hs sourceTop source_top_fixed x⟩
  exact GroundCheck.arbitrary_checkName_admitted (A).codeGround (A).model (Transport.checkRootCoding A) sourceTop
    (show x ∈ (A).codeGround.ground from Set.mem_univ _)

theorem product_check_pool (x : ZFSet.{u}) :
    let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
    x ∈ (B).carrier → Name.check Qtop x ∈ (B).Pool := by
  let _ : MulAction (GroupGerm U) (P × R) := productActualAction U hκ hc tails normal nonnull i₀
  change x ∈ (B).carrier → Name.check Qtop x ∈ (B).Pool
  intro hx
  refine ⟨?_,UniformSupportChoice.ActualNameBridge.check_hs Qtop
    (product_top_fixed U hκ hc tails normal nonnull i₀) x⟩
  exact GroundCheck.arbitrary_checkName_admitted (B).codeGround (B).model (Transport.checkRootCoding B) Qtop hx

end
end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

#print axioms KYGroundModel.ForcingTransfer.Transport.nameImage_check_literal
#print axioms KaragilaYuan.GroundUltrapower.Actual.PosetPresentation.actual_nameImage_check
