import KYCor26LiteralBucketName
import KYSyntacticCardinalPreservationInternal

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableSlice
open KYGroundModel.PortableMeasure (NamedChoice)
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act top : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "Laws" => native_code_laws R M Q G I Inc Act
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z₀])) := ⟨Laws⟩
variable (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
variable (j₀ : A) (hj₀ : R j₀ I)
variable (fixedTop : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
variable (hSupp : MeetSupports R M G I Inc)
local notation "ck" => literalCheck R M Q G I Inc Act top ht j₀ hj₀ fixedTop
include ht htop j₀ hj₀ fixedTop hSupp in
theorem pool_enum_member_matches
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (MW : WModelOfZF (genericMem B₀ F hF))
    (g : A₀) {D m b L : A}
    (hb : PoolBucket R M Q G I Inc Act D m top b)
    (hG : EnumRoot R M top L b g.val) (p : GenericModel B₀ F hF) :
    let V := genericMem B₀ F hF
    let vm := classOf B₀ F hF
    V p (vm g) ↔ ∃ k : A₀, ∃ j : A,
      PoolSelected R M Q G I Inc Act D m k.val ∧
      ordEdge R M L (pair R M top k.val) j ∧ p=pair V MW (vm (ck j)) (vm k) := by
  dsimp only
  let V := genericMem B₀ F hF
  let vm := classOf B₀ F hF
  have topOnly (p q : A) (h : R (pair R M p q) g.val) : p=top := by
    obtain ⟨x,_,_,h,_,_,_⟩ := (enumRoot_entry R M hG p q).1 h
    exact ((poolBucket_entry R M hb p x).1 h).1
  refine (top_root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,z₀] g top ht htop topOnly
    (fun w hw => native_HSCode_child R M Q G I Inc Act g w ⟨top,ht,hw⟩)
    F hF meet p).trans ?_
  let mkPair := pairHS R M Q G I Inc Act top ht fixedTop hSupp
  have hPair (j : A) (k : A₀) : vm (mkPair (ck j) k)=pair V MW (vm (ck j)) (vm k) :=
    pairHS_eval R M Q G I Inc Act top ht fixedTop hSupp htop F hF meet MW (ck j) k
  constructor
  · rintro ⟨w,hw,hEval⟩
    obtain ⟨x,j,c,h,hi,hc,he⟩ := (enumRoot_entry R M hG top w.val).1 hw
    have hx := ((poolBucket_entry R M hb top x).1 h).2
    let k : A₀ := ⟨x,(native_iff_closedHS R M Q G I Inc Act x).2 hx.2.1⟩
    have ec := check_unique R M hc (literalCheck_exact R M Q G I Inc Act top ht j₀ hj₀ fixedTop j)
    have ew : w=mkPair (ck j) k := Subtype.ext
      (he.trans (congrArg (fun p => pairName R M top p x) ec))
    exact ⟨k,j,hx,hi,hEval.trans ((congrArg vm ew).trans (hPair j k))⟩
  · rintro ⟨k,j,hk,hi,ep⟩
    refine ⟨mkPair (ck j) k,(enumRoot_entry R M hG top _).2 ?_,?_⟩
    · exact ⟨k.val,j,(ck j).val,(poolBucket_entry R M hb top k.val).2 ⟨rfl,hk⟩,hi,
        literalCheck_exact R M Q G I Inc Act top ht j₀ hj₀ fixedTop j,rfl⟩
    · exact ep.trans (hPair j k).symm

include ht htop in
theorem pool_bucket_member_matches
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (b : A₀) {D m : A} (hb : PoolBucket R M Q G I Inc Act D m top b.val)
    (p : GenericModel B₀ F hF) :
    let V := genericMem B₀ F hF
    let vm := classOf B₀ F hF
    V p (vm b) ↔ ∃ k : A₀, PoolSelected R M Q G I Inc Act D m k.val ∧ p=vm k := by
  dsimp only
  refine (top_root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,z₀] b top ht htop (fun q x h => ((poolBucket_entry R M hb q x).1 h).1)
    (fun x h => native_HSCode_child R M Q G I Inc Act b x ⟨top,ht,h⟩)
    F hF meet p).trans ?_
  exact exists_congr (fun k => and_congr_left (fun _ => by
    exact (poolBucket_entry R M hb top k.val).trans ⟨And.right,fun h => ⟨rfl,h⟩⟩))

#print axioms pool_enum_member_matches
#print axioms pool_bucket_member_matches
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
