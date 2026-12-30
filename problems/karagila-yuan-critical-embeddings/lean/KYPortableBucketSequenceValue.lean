import KYPortableBucketSequence
import KYPortableBucketChoice
import KYPortableCheckOmega

/-! Semantics of the actual bucket sequence. A relation output is reached
by three genuine child steps in a name for its Kuratowski graph. This
supplies coverage without external rank bounds or a choice of witnesses
inside the symmetric target. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableBucket
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableMove PortableCheck
open KYForcingNames.Atomic (GenericOver)
open KYGroundModel.PortableMeasure (edge)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1000000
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
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,zero])) := ⟨Laws⟩

def bucketCheck (x : A) : H :=
  literalCheck R M Q G I Inc Act top S.topCondition S.nonempty.choose S.nonempty.choose_spec S.topFixed x

local notation "ck" => bucketCheck R M Q G I Inc Act top Ω S
local notation "pairHS" => PortableSlice.pairHS R M Q G I Inc Act top S.topCondition S.topFixed S.meet

theorem bucket_sequence_codes {a : H} (D : BucketSequenceData R M Q G I Inc Act top Ω a) (p v : A) :
    R (pair R M p v) D.graph.val ↔
      p=top ∧ ∃ n : {n : A // R n Ω}, v=(pairHS (ck n.val) (D.bucket n)).val := by
  rw [bucket_sequence_entry R M D.exactGraph]
  apply Iff.and Iff.rfl
  constructor
  · rintro ⟨n,c,b,hn,hc,hb,he⟩
    have hCheck := literalCheck_exact R M Q G I Inc Act top S.topCondition
      S.nonempty.choose S.nonempty.choose_spec S.topFixed n
    have ec := check_unique R M hc hCheck
    have eb := ext R M b (D.bucket ⟨n,hn⟩).val (fun w => (hb w).trans ((D.exactBucket ⟨n,hn⟩) w).symm)
    exact ⟨⟨n,hn⟩,he.trans (congrArg₂ (PortableSlice.pairName R M top) ec eb)⟩
  · rintro ⟨n,he⟩
    exact ⟨n.val,(ck n.val).val,(D.bucket n).val,n.property,
      literalCheck_exact R M Q G I Inc Act top S.topCondition
        S.nonempty.choose S.nonempty.choose_spec S.topFixed n.val,D.exactBucket n,he⟩

variable (F : Set (Cond R nativeLanguage (nativeValues R M Q G I Inc Act)))
variable (hF : GenericOver (obligations
  (codeFrame R nativeLanguage (nativeValues R M Q G I Inc Act)
    (native_code_laws R M Q G I Inc Act))) F)
local notation "mem" => genericMem B F hF
local notation "cl" => classOf B F hF
local notation "W" => GenericModel B F hF
include R M Q G I Inc Act F in
def MeetsGround : Prop :=
  ∀ y : A, (∀ p : P, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y
variable (meet : MeetsGround R M Q G I Inc Act F)
variable (ZF : WModelOfZF (genericMem
  (codeFrame R nativeLanguage (nativeValues R M Q G I Inc Act)
    (native_code_laws R M Q G I Inc Act)) F hF))

include F hF meet ZF in
theorem rooted_pair_eval_native {K : Type u} (x y : K → H) (t : H)
    (hT : ∀ p v, R (pair R M p v) t.val ↔ p=top ∧ ∃ k, v=(pairHS (x k) (y k)).val)
    (u v : W) :
    edge mem ZF (cl t) u v ↔ ∃ k, u=cl (x k) ∧ v=cl (y k) := by
  have read (k : K) := PortableSlice.pairHS_eval R M Q G I Inc Act top S.topCondition
    S.topFixed S.meet S.topLargest F hF meet ZF (x k) (y k)
  change mem (pair mem ZF u v) (cl t) ↔ _
  refine (top_root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,zero] t top S.topCondition S.topLargest
    (fun p z h => ((hT p z).1 h).1)
    (fun z h => native_HSCode_child R M Q G I Inc Act t z ⟨top,S.topCondition,h⟩)
    F hF meet (pair mem ZF u v)).trans ?_
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨_,k,eq⟩ := (hT top w.val).1 hw
    have e : w=pairHS (x k) (y k) := Subtype.ext eq
    exact ⟨k,pair_inj mem ZF (he.trans ((congrArg cl e).trans (read k)))⟩
  · rintro ⟨k,hu,hv⟩
    exact ⟨pairHS (x k) (y k),(hT top _).2 ⟨rfl,k,rfl⟩,
      (congrArg₂ (pair mem ZF) hu hv).trans (read k).symm⟩

include F hF meet ZF in
theorem bucket_sequence_eval {a : H} (D : BucketSequenceData R M Q G I Inc Act top Ω a) (u v : W) :
    edge mem ZF (cl D.graph) u v ↔
      ∃ n : {n : A // R n Ω}, u=cl (ck n.val) ∧ v=cl (D.bucket n) :=
  rooted_pair_eval_native R M Q G I Inc Act top Ω S F hF meet ZF
    (fun n : {n : A // R n Ω} => ck n.val) D.bucket D.graph
    (bucket_sequence_codes R M Q G I Inc Act top Ω S D) u v

include S F hF meet in
theorem bucket_value_eval {a : H} (D : BucketSequenceData R M Q G I Inc Act top Ω a)
    (n : {n : A // R n Ω}) (v : W) :
    mem v (cl (D.bucket n)) ↔ ∃ y : H, R y.val D.pool ∧
      Fixed R M Q G Inc Act zero n.val y.val ∧ v=cl y := by
  have h := D.exactBucket n
  refine (top_root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,zero] (D.bucket n) top S.topCondition S.topLargest
    (fun q z hq => ((bucket_root_entry R M h q z).1 hq).1)
    (fun z hz => native_HSCode_child R M Q G I Inc Act (D.bucket n) z ⟨top,S.topCondition,hz⟩)
    F hF meet v).trans ?_
  constructor
  · rintro ⟨y,hy,e⟩
    obtain ⟨_,ha,hf⟩ := (bucket_root_entry R M h top y.val).1 hy
    exact ⟨y,ha,hf,e⟩
  · rintro ⟨y,ha,hf,e⟩
    exact ⟨y,(bucket_root_entry R M h top y.val).2 ⟨rfl,ha,hf⟩,e⟩

include F hF meet in
theorem child_valued (a : H) {v : W} (hv : mem v (cl a)) :
    ∃ b : H, child R M Q b.val a.val ∧ v=cl b := by
  obtain ⟨p,_,b,h,e⟩ := (@root_eval_atomic_ground A R M 5 nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,zero] ⟨Laws⟩ a (fun p y h => native_HSCode_child R M Q G I Inc Act a y
      ⟨p.val,p.property,h⟩) F hF meet v).1 hv
  exact ⟨b,⟨p.val,p.property,h⟩,e⟩

include F hF meet ZF in
theorem output_has_descendant_name (a : H) (i y : W) (he : edge mem ZF (cl a) i y) :
    ∃ b : H, RankedReach R M Q a.val b.val ∧ y=cl b := by
  have he' : mem (pair mem ZF i y) (cl a) := he
  obtain ⟨p,hp,ep⟩ := child_valued R M Q G I Inc Act F hF meet a he'
  have hu : mem (upair mem ZF i y) (cl p) :=
    ep ▸ (mem_upair mem ZF _ _ _).2 (.inr rfl)
  obtain ⟨u,hu',eu⟩ := child_valued R M Q G I Inc Act F hF meet p hu
  have hy : mem y (cl u) := eu ▸ (mem_upair mem ZF _ _ _).2 (.inr rfl)
  obtain ⟨b,hb,be⟩ := child_valued R M Q G I Inc Act F hF meet u hy
  have r0 := rankedReach_self R M Q a.val
  exact ⟨b,rankedReach_child R M (rankedReach_child R M (rankedReach_child R M r0 hp) hu') hb,be⟩

include F hF meet ZF in
theorem bucket_sequence_covers_output {a : H} (D : BucketSequenceData R M Q G I Inc Act top Ω a)
    (i y : W) (he : edge mem ZF (cl a) i y) :
    ∃ n : {n : A // R n Ω},
      edge mem ZF (cl D.graph) (cl (ck n.val)) (cl (D.bucket n)) ∧ mem y (cl (D.bucket n)) := by
  obtain ⟨b,hb,eq⟩ := output_has_descendant_name R M Q G I Inc Act F hF meet ZF a i y he
  have bHS := (PortableSlice.native_iff_closedHS R M Q G I Inc Act b.val).1 b.property
  have loc := (closedHS_iff_every_internal_descendant R M b.val Q G I Inc Act zero).1
    bHS b.val (fun _ h _ => h)
  obtain ⟨n,hn,hfix⟩ := (uniformSym_exact R M b.val Q G I Inc Act zero).1 loc.2
  let j : {n : A // R n Ω} := ⟨n,S.index_exact.symm ▸ hn⟩
  exact ⟨j,(bucket_sequence_eval R M Q G I Inc Act top Ω S F hF meet ZF D _ _).2 ⟨j,rfl,rfl⟩,
    (bucket_value_eval R M Q G I Inc Act top Ω S F hF meet D j y).2
      ⟨b,(D.exactPool b.val).2 hb,hfix,eq⟩⟩

include F hF meet ZF in
theorem checked_omega_agrees (hΩ : Ω=InternalOmega.omega R M) :
    cl (ck Ω)=InternalOmega.omega mem ZF :=
  (congrArg (fun x => cl (ck x)) hΩ).trans
    (omega_agrees_of_exact_members R M mem ZF (fun x => cl (ck x))
      (literalCheck_eval_members R M Q G I Inc Act top S.topCondition S.topLargest
        S.nonempty.choose S.nonempty.choose_spec S.topFixed F hF meet))

include F hF meet ZF in
theorem checked_bucket_index (hΩ : Ω=InternalOmega.omega R M) (n : {n : A // R n Ω}) :
    mem (cl (ck n.val)) (InternalOmega.omega mem ZF) := by
  rw [← checked_omega_agrees R M Q G I Inc Act top Ω S F hF meet ZF hΩ]
  exact (literalCheck_eval_members R M Q G I Inc Act top S.topCondition S.topLargest
    S.nonempty.choose S.nonempty.choose_spec S.topFixed F hF meet Ω _).2 ⟨n.val,n.property,rfl⟩

#print axioms bucket_sequence_eval
#print axioms bucket_sequence_covers_output
#print axioms checked_bucket_index
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableBucket
