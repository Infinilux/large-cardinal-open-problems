import KYRemark32SequenceEval
import KYPortableTrivialCollapseChoice
import KYPortableReindexedRootReader

/-! Ground-owned names have an ordinary set table of their evaluations,
indexed by the checked *raw codes*, not by their possibly equal
values. In particular the literal children of any one ordinary name
supply a table covering every member of its evaluation. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF InternalSeed InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS PortableMove PortableCheck PortableSlice
open PortableTrivial
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q top : A) (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
local notation "z" => InternalOmega.zero R M
local notation "G" => unitGroup R M
local notation "I" => unitIndex R M
local notation "Inc" => unitIncidence R M
local notation "Act" => identityAction R M Q
local notation "d" => nativeValues R M Q (unitGroup R M) (unitIndex R M) (unitIncidence R M) (identityAction R M Q)
local notation "laws" => native_code_laws R M Q (unitGroup R M) (unitIndex R M) (unitIncidence R M) (identityAction R M Q)
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d laws
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨laws⟩
include top ht in
def ordinaryCheckedCode (Fo : Set P₀) (fo : GenericOver (obligations B₀) Fo)
    (b : A) : GenericModel B₀ Fo fo :=
  classOf B₀ Fo fo (literalCheck R M Q G I Inc Act top ht z (unitIndex_nonempty R M)
    (fun g hg => identityAction_fixed R M Q g hg top ht) b)

include htop in
theorem ordinaryCheckedCode_members
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (x : A) (y : GenericModel B₀ F hF) :
    (genericMem B₀ F hF) y (ordinaryCheckedCode R M Q top ht F hF x) ↔ ∃ b, R b x ∧ y=ordinaryCheckedCode R M Q top ht F hF b :=
  literalCheck_eval_members R M Q G I Inc Act top ht htop z (unitIndex_nonempty R M)
    (fun g hg => identityAction_fixed R M Q g hg top ht) F hF meet x y

include htop in
theorem ordinaryCheckedCode_injective
    (F : Set P₀) (hF : GenericOver (obligations B₀) F) : Function.Injective (ordinaryCheckedCode R M Q top ht F hF) :=
  literalCheck_eval_injective R M Q G I Inc Act top ht htop z (unitIndex_nonempty R M)
    (fun g hg => identityAction_fixed R M Q g hg top ht) F hF

include htop in
theorem exists_ordinary_evaluation_table
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (W : WModelOfZF (genericMem B₀ F hF))
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    {D : A}
    (proper : ∀ b, R b D → Proper R M Q b) :
    ∃ E : (GenericModel B₀ F hF), ∀ w, (genericMem B₀ F hF) w E ↔
      ∃ b : A₀, R b.val D ∧ w=pair (genericMem B₀ F hF) W (ordinaryCheckedCode R M Q top ht F hF b.val) (classOf B₀ F hF b) := by
  let L := conditionDiagonal R M D
  have hL (b c : A) : R (pair R M b c) L ↔ R b D ∧ b=c := conditionDiagonal_pair R M D b c
  have idRead (b : A) (hb : R b D) : Edge R M L b b := by
    exact (hL b b).2 ⟨hb,rfl⟩
  have hFn (b : A) (hb : R b D) : ∃! c, R (pair R M b c) L :=
    ⟨b,idRead b hb,fun c hc => ((hL b c).1 hc).2.symm⟩
  have fixed (g : A) (hg : R g G) := identityAction_fixed R M Q g hg top ht
  have hHS (b c : A) (hb : R b D) (hc : R (pair R M b c) L) :
      ClosedHS R M c Q G I Inc Act z :=
    (trivial_closedHS_iff_proper R M Q c).2 (proper c (((hL b c).1 hc).2 ▸ hb))
  obtain ⟨E,hE⟩ := exists_evaluated_sequence R M Q G I Inc Act top ht htop fixed
    (unit_meetSupports R M) (unitIndex_nonempty R M) hFn hHS
    (fun g hg _ _ c _ _ => identityAction_name_self R M Q g z c hg) F hF W meet
  refine ⟨E,fun w => (hE w).trans ⟨?_,?_⟩⟩
  · rintro ⟨b,hb,c,n,hc,hn,e⟩
    have eb : n.val=b := ((hL b n.val).1 hn).2.symm
    have ec : c=literalCheck R M Q G I Inc Act top ht z (unitIndex_nonempty R M) fixed b :=
      Subtype.ext (check_unique R M hc (literalCheck_exact R M Q G I Inc Act top ht z
         (unitIndex_nonempty R M) fixed b))
    exact ⟨n,eb.symm ▸ hb,by simpa only [ec,eb,ordinaryCheckedCode] using e⟩
  · rintro ⟨b,hb,e⟩
    exact ⟨b.val,hb,literalCheck R M Q G I Inc Act top ht z (unitIndex_nonempty R M) fixed b.val,b,
      literalCheck_exact R M Q G I Inc Act top ht z (unitIndex_nonempty R M) fixed b.val,idRead b.val hb,e⟩

include htop in
/-- The owned child-code pool for a single native name. Using the root
reader, this table hits every member of the evaluated name and requires
no ambient choice of representatives. -/
theorem exists_ordinary_child_evaluation_table
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (W : WModelOfZF (genericMem B₀ F hF))
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (a : A₀) :
    ∃ D : A, (∀ b, R b D ↔ child R M Q b a.val) ∧
      ∃ E : (GenericModel B₀ F hF),
      (∀ w, (genericMem B₀ F hF) w E ↔ ∃ b : A₀, R b.val D ∧ w=pair (genericMem B₀ F hF) W (ordinaryCheckedCode R M Q top ht F hF b.val) (classOf B₀ F hF b)) ∧
      ∀ y, (genericMem B₀ F hF) y (classOf B₀ F hF a) → ∃ b : A₀, R b.val D ∧ classOf B₀ F hF b=y := by
  let P : Def R (fun b => child R M Q b a.val) :=
    ⟨2,childAt 1 0 2,![a.val,Q],fun _ => realize_childAt_any R M 1 0 2 _⟩
  let bound := sUnion R M (sUnion R M a.val)
  let D := sep R M bound P
  have read (b : A) : R b D ↔ child R M Q b a.val :=
    (mem_sep R M bound P b).trans ⟨And.right,fun hc => by
      obtain ⟨p,hp,hb⟩ := hc
      have hm : R (upair R M p b) (sUnion R M a.val) :=
        (mem_sUnion R M _ _).2 ⟨pair R M p b,hb,(mem_upair R M _ _ _).2 (Or.inr rfl)⟩
      exact ⟨(mem_sUnion R M _ _).2 ⟨upair R M p b,hm,(mem_upair R M _ _ _).2 (Or.inr rfl)⟩,p,hp,hb⟩⟩
  have proper (b : A) (hb : R b D) : Proper R M Q b :=
    (ordinary_guard_exact R M Q b).1
      (native_HSCode_child R M Q G I Inc Act a b ((read b).1 hb))
  obtain ⟨E,hE⟩ := exists_ordinary_evaluation_table R M Q top ht htop F hF W meet proper
  refine ⟨D,read,E,hE,?_⟩
  intro y hy
  have rr := PortableTail.native_rootReader R M Q G I Inc Act F hF meet
  obtain ⟨p,_,b,hb,he⟩ := (rr.mem y a).1 hy
  exact ⟨b,(read b.val).2 ⟨p.val,p.property,hb⟩,he.symm⟩

#print axioms exists_ordinary_evaluation_table
#print axioms exists_ordinary_child_evaluation_table
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
