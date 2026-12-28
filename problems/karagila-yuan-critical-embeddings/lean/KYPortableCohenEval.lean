import KYPortableCohenHS
import KYPortableCheckOmega
import KYPortableSliceRootEval

set_option Elab.async false
set_option maxHeartbeats 2500000

/-! Exact interpretations of the actual Cohen row and block names
in the original generic term quotient. No separate evaluation model
or standardness assumption on internal ordinals is used. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF
open KYGroundModel ZFSyntax GroundHS GroundNameAction
open KYForcingNames.Atomic (GenericOver)
open PortableCheck
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q L top G I Inc Act a n one i : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z₀])) :=
  ⟨native_code_laws R M Q G I Inc Act⟩

variable (S : Actions R M Q L top G I Inc Act a n one i)

def literalRow (ξ : {x : A // R x L}) : A₀ := by
  let t := Classical.choose (existsUnique_rowName R M Q L top a n ξ.val one).exists
  have ht : RowName R M Q L top a n ξ.val one t :=
    Classical.choose_spec (existsUnique_rowName R M Q L top a n ξ.val one).exists
  exact ⟨t,(realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend t d)).mpr
    (row_closedHS_of_actions R M S ξ ht)⟩

theorem literalRow_exact (ξ : {x : A // R x L}) :
    RowName R M Q L top a n ξ.val one (literalRow R M Q L top G I Inc Act a n one i S ξ).val :=
  Classical.choose_spec (existsUnique_rowName R M Q L top a n ξ.val one).exists

def literalBlock : A₀ := by
  let t := Classical.choose (existsUnique_blockName R M Q L top a n one).exists
  have ht : BlockName R M Q L top a n one t :=
    Classical.choose_spec (existsUnique_blockName R M Q L top a n one).exists
  exact ⟨t,(realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend t d)).mpr
    (block_closedHS_of_actions R M S ht)⟩

theorem literalBlock_exact :
    BlockName R M Q L top a n one (literalBlock R M Q L top G I Inc Act a n one i S).val :=
  Classical.choose_spec (existsUnique_blockName R M Q L top a n one).exists

theorem literalRow_eval_members (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y) (ξ : {x : A // R x L}) (v : GenericModel B₀ F hF) :
    genericMem B₀ F hF v (classOf B₀ F hF (literalRow R M Q L top G I Inc Act a n one i S ξ)) ↔
      ∃ δ, R δ L ∧ (∃ p∈F, R (tuple R M a n ξ.val δ one) p.val) ∧
        v=classOf B₀ F hF (literalCheck R M Q G I Inc Act top S.topCondition i S.supportIn S.topFixed δ) := by
  let row := literalRow R M Q L top G I Inc Act a n one i S ξ
  let ck := literalCheck R M Q G I Inc Act top S.topCondition i S.supportIn S.topFixed
  have hRow : RowName R M Q L top a n ξ.val one row.val := literalRow_exact R M Q L top G I Inc Act a n one i S ξ
  have hCheck := literalCheck_exact R M Q G I Inc Act top S.topCondition i S.supportIn S.topFixed
  have childHS (r : P₀) (y : A) (hy : R (pair R M r.val y) row.val) :
      realize R nativeLanguage.hs (extend y d) :=
    native_HSCode_child R M Q G I Inc Act row y ⟨r.val,r.property,hy⟩
  change genericMem B₀ F hF v (classOf B₀ F hF row) ↔ _
  refine (root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,z₀] row childHS F hF meet v).trans ?_
  constructor
  · rintro ⟨r,hr,y,hy,hv⟩
    obtain ⟨_,δ,hδ,hbit,hcode⟩ := (row_entry R M hRow r.val y.val).mp hy
    have e : y=ck δ := Subtype.ext (check_unique R M hcode (hCheck δ))
    exact ⟨δ,hδ,⟨r,hr,hbit⟩,hv.trans (congrArg (classOf B₀ F hF) e)⟩
  · rintro ⟨δ,hδ,⟨r,hr,hbit⟩,hv⟩
    exact ⟨r,hr,ck δ,(row_entry R M hRow r.val (ck δ).val).mpr
      ⟨r.property,δ,hδ,hbit,hCheck δ⟩,hv⟩

theorem literalRow_check_mem (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y) (ξ : {x : A // R x L}) (δ : A) :
    genericMem B₀ F hF
        (classOf B₀ F hF (literalCheck R M Q G I Inc Act top S.topCondition i S.supportIn S.topFixed δ))
        (classOf B₀ F hF (literalRow R M Q L top G I Inc Act a n one i S ξ)) ↔
      R δ L ∧ ∃ p∈F, R (tuple R M a n ξ.val δ one) p.val := by
  rw [literalRow_eval_members R M Q L top G I Inc Act a n one i S F hF meet]
  constructor
  · rintro ⟨δ',hδ',hbit,he⟩
    have e := literalCheck_eval_injective R M Q G I Inc Act top S.topCondition
      S.topLargest i S.supportIn S.topFixed F hF he
    exact e.symm ▸ And.intro hδ' hbit
  · rintro ⟨hδ,hBit⟩
    exact ⟨δ,hδ,hBit,rfl⟩

theorem literalBlock_eval_members (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y) (v : GenericModel B₀ F hF) :
    genericMem B₀ F hF v (classOf B₀ F hF (literalBlock R M Q L top G I Inc Act a n one i S)) ↔
      ∃ ξ : {x : A // R x L}, v=classOf B₀ F hF (literalRow R M Q L top G I Inc Act a n one i S ξ) := by
  let block := literalBlock R M Q L top G I Inc Act a n one i S
  let row := literalRow R M Q L top G I Inc Act a n one i S
  have hBlock : BlockName R M Q L top a n one block.val := literalBlock_exact R M Q L top G I Inc Act a n one i S
  have hRow := literalRow_exact R M Q L top G I Inc Act a n one i S
  have childHS (y : A) (hy : R (pair R M top y) block.val) :
      realize R nativeLanguage.hs (extend y d) :=
    native_HSCode_child R M Q G I Inc Act block y ⟨top,S.topCondition,hy⟩
  change genericMem B₀ F hF v (classOf B₀ F hF block) ↔ _
  refine (top_root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,z₀] block top S.topCondition S.topLargest
    (fun q y h => ((block_entry R M hBlock q y).mp h).1) childHS F hF meet v).trans ?_
  constructor
  · rintro ⟨y,hy,hv⟩
    obtain ⟨_,ξ,hξ,hcode⟩ := (block_entry R M hBlock top y.val).mp hy
    have e : y=row ⟨ξ,hξ⟩ := Subtype.ext (ext R M _ _ fun w =>
      (hcode w).trans ((hRow ⟨ξ,hξ⟩) w).symm)
    exact ⟨⟨ξ,hξ⟩,hv.trans (congrArg (classOf B₀ F hF) e)⟩
  · rintro ⟨ξ,hv⟩
    exact ⟨row ξ,(block_entry R M hBlock top (row ξ).val).mpr ⟨rfl,ξ.val,ξ.property,hRow ξ⟩,hv⟩

#print axioms literalRow_check_mem
#print axioms literalBlock_eval_members
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
