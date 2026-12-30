import KYPortableBucketEnumeration
import KYPortableBucketSequenceValue

/-! Each literal bucket has an ordinal enumeration in the symmetric quotient.
Neither its construction nor its semantics assumes target Choice. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableBucket
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableMove PortableCheck
open KYForcingNames.Atomic (GenericOver)
open KYGroundModel.PortableMeasure (edge NamedChoice CompleteMeasure)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act top Ω : A) (S : BucketActions R M Q G I Inc Act top Ω)
local notation "zero" => InternalOmega.zero R M
local notation "V" => nativeValues R M Q G I Inc Act
local notation "P" => Cond R nativeLanguage V
local notation "H" => HSCode R nativeLanguage V
local notation "Laws" => native_code_laws R M Q G I Inc Act
local notation "B" => codeFrame R nativeLanguage V Laws
local instance : Preorder P := codePreorder R nativeLanguage V Laws
local notation "ck" => bucketCheck R M Q G I Inc Act top Ω S
local notation "pairHS" => PortableSlice.pairHS R M Q G I Inc Act top S.topCondition S.topFixed S.meet
variable (F : Set (Cond R nativeLanguage (nativeValues R M Q G I Inc Act)))
variable (hF : GenericOver (obligations
  (codeFrame R nativeLanguage (nativeValues R M Q G I Inc Act)
    (native_code_laws R M Q G I Inc Act))) F)
local notation "mem" => genericMem B F hF
local notation "cl" => classOf B F hF
local notation "W" => GenericModel B F hF
variable (meet : MeetsGround R M Q G I Inc Act F)
variable (ZF : WModelOfZF (genericMem
  (codeFrame R nativeLanguage (nativeValues R M Q G I Inc Act)
    (native_code_laws R M Q G I Inc Act)) F hF))

include S F hF meet in
theorem bucket_check_members (x : A) (v : W) :
    mem v (cl (ck x)) ↔ ∃ a, R a x ∧ v=cl (ck a) :=
  literalCheck_eval_members R M Q G I Inc Act top S.topCondition S.topLargest
    S.nonempty.choose S.nonempty.choose_spec S.topFixed F hF meet x v

include S F hF in
theorem bucket_check_injective : Function.Injective (fun a => cl (ck a)) :=
  literalCheck_eval_injective R M Q G I Inc Act top S.topCondition S.topLargest
    S.nonempty.choose S.nonempty.choose_spec S.topFixed F hF

include S F hF meet in
theorem bucket_check_ordinal {O : A} (hO : CodedOrdinal R O) :
    CodedOrdinal mem (cl (ck O)) := by
  refine ⟨?_,?_⟩
  · intro x y hxy hy
    obtain ⟨b,hb,rfl⟩ := (bucket_check_members R M Q G I Inc Act top Ω S F hF meet O y).1 hy
    obtain ⟨a,ha,rfl⟩ := (bucket_check_members R M Q G I Inc Act top Ω S F hF meet b x).1 hxy
    exact (bucket_check_members R M Q G I Inc Act top Ω S F hF meet O _).2 ⟨a,hO.1 a b ha hb,rfl⟩
  · intro x y hx hy
    obtain ⟨a,ha,rfl⟩ := (bucket_check_members R M Q G I Inc Act top Ω S F hF meet O x).1 hx
    obtain ⟨b,hb,rfl⟩ := (bucket_check_members R M Q G I Inc Act top Ω S F hF meet O y).1 hy
    rcases hO.2 a b ha hb with e|hab|hba
    · exact .inl (congrArg (fun z => cl (ck z)) e)
    · exact .inr (.inl ((bucket_check_members R M Q G I Inc Act top Ω S F hF meet b _).2 ⟨a,hab,rfl⟩))
    · exact .inr (.inr ((bucket_check_members R M Q G I Inc Act top Ω S F hF meet a _).2 ⟨b,hba,rfl⟩))

variable {a : HSCode R nativeLanguage (nativeValues R M Q G I Inc Act)} {n : {n : A // R n Ω}}
variable {D : BucketSequenceData R M Q G I Inc Act top Ω a}
variable (E : BucketEnumData R M Q G I Inc Act top Ω D n)

def ordinalLabel (b : {b : A // R b E.candidates}) : A :=
  (E.ordinalLabels.graph.total b.val b.property).choose

theorem ordinalLabel_read (b : {b : A // R b E.candidates}) :
    R (ordinalLabel R M Q G I Inc Act top Ω E b) E.ord ∧
      edge R M E.labels b.val (ordinalLabel R M Q G I Inc Act top Ω E b) :=
  (E.ordinalLabels.graph.total b.val b.property).choose_spec

def candidateHS (b : {b : A // R b E.candidates}) : H := by
  refine ⟨b.val,(PortableSlice.native_iff_closedHS R M Q G I Inc Act b.val).2 ?_⟩
  have hA := (PortableSlice.native_iff_closedHS R M Q G I Inc Act a.val).1 a.property
  have h := ((E.exactCandidates b.val).1 b.property).1
  exact closedHS_of_descendant R M hA ((D.exactPool b.val).1 h)

local notation "lab" => ordinalLabel R M Q G I Inc Act top Ω E
local notation "name" => candidateHS R M Q G I Inc Act top Ω E

theorem enumeration_codes (p b : A) :
    R (pair R M p b) E.code.val ↔ p=top ∧
      ∃ x : {x : A // R x E.candidates}, b=(pairHS (ck (lab x)) (name x)).val := by
  rw [enumeration_root_entry R M E.exactCode]
  apply Iff.and Iff.rfl
  constructor
  · rintro ⟨x,i,c,hx,hi,hc,he⟩
    let y : {v : A // R v E.candidates} := ⟨x,hx⟩
    have e : i=lab y := E.ordinalLabels.graph.single x i (lab y) hi
      (ordinalLabel_read R M Q G I Inc Act top Ω E y).2
    have hc' : Check R top (lab y) (ck (lab y)).val :=
      literalCheck_exact R M Q G I Inc Act top S.topCondition S.nonempty.choose
        S.nonempty.choose_spec S.topFixed (lab y)
    have ec := check_unique R M (e ▸ hc) hc'
    refine ⟨y,he.trans ?_⟩
    exact congrArg (fun c' => PortableSlice.pairName R M top c' x) ec
  · rintro ⟨x,he⟩
    exact ⟨x.val,lab x,(ck (lab x)).val,x.property,
      (ordinalLabel_read R M Q G I Inc Act top Ω E x).2,
      literalCheck_exact R M Q G I Inc Act top S.topCondition S.nonempty.choose
        S.nonempty.choose_spec S.topFixed (lab x),he⟩

include S F hF meet ZF in
theorem enumeration_eval (i y : W) :
    edge mem ZF (cl E.code) i y ↔
      ∃ x : {x : A // R x E.candidates}, i=cl (ck (lab x)) ∧ y=cl (name x) :=
  rooted_pair_eval_native R M Q G I Inc Act top Ω S F hF meet ZF
    (fun x => ck (lab x)) name E.code (enumeration_codes R M Q G I Inc Act top Ω S E) i y

include S F hF meet ZF in
theorem bucket_enumeration_target :
    InternalZF.PortableBucket.Enumeration mem ZF (cl (D.bucket n)) (cl (ck E.ord)) (cl E.code) := by
  refine ⟨bucket_check_ordinal R M Q G I Inc Act top Ω S F hF meet E.ordinalLabels.ordinal,?_,?_⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨x,hP,hF',he⟩ := (bucket_value_eval R M Q G I Inc Act top Ω S F hF meet D n y).1 hy
      let z : {z : A // R z E.candidates} := ⟨x.val,(E.exactCandidates x.val).2 ⟨hP,hF'⟩⟩
      refine ⟨cl (ck (lab z)),?_,(enumeration_eval R M Q G I Inc Act top Ω S F hF meet ZF E _ _).2 ⟨z,rfl,?_⟩⟩
      · exact (bucket_check_members R M Q G I Inc Act top Ω S F hF meet E.ord _).2
          ⟨lab z,(ordinalLabel_read R M Q G I Inc Act top Ω E z).1,rfl⟩
      · exact he.trans (congrArg cl (Subtype.ext (rfl : x.val = (name z).val)))
    · rintro ⟨i,_,hi⟩
      obtain ⟨x,_,hey⟩ := (enumeration_eval R M Q G I Inc Act top Ω S F hF meet ZF E i y).1 hi
      obtain ⟨hp,hf⟩ := (E.exactCandidates x.val).1 x.property
      exact (bucket_value_eval R M Q G I Inc Act top Ω S F hF meet D n y).2 ⟨name x,hp,hf,hey⟩
  · intro i _ y z hy hz
    obtain ⟨x,hix,hyx⟩ := (enumeration_eval R M Q G I Inc Act top Ω S F hF meet ZF E i y).1 hy
    obtain ⟨u,hiu,hzu⟩ := (enumeration_eval R M Q G I Inc Act top Ω S F hF meet ZF E i z).1 hz
    have el : lab x = lab u := bucket_check_injective R M Q G I Inc Act top Ω S F hF (hix.symm.trans hiu)
    have ex : x.val=u.val := E.ordinalLabels.injective x.val u.val (lab x)
      (ordinalLabel_read R M Q G I Inc Act top Ω E x).2
      (el.symm ▸ (ordinalLabel_read R M Q G I Inc Act top Ω E u).2)
    exact hyx.trans ((congrArg (fun w => cl (name w)) (Subtype.ext ex)).trans hzu.symm)

#print axioms bucket_check_ordinal
#print axioms bucket_enumeration_target
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableBucket

