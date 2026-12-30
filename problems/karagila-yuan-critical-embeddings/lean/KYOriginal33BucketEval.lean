import KYOriginal33BucketName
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
theorem supported_enum_matches
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (MW : WModelOfZF (genericMem B₀ F hF))
    (a g : A₀) {s b L : A}
    (hb : TopBucket R M Q G Inc Act z₀ a.val s top b)
    (hG : EnumRoot R M top L b g.val) (i y : GenericModel B₀ F hF) :
    let V := genericMem B₀ F hF
    let vm := classOf B₀ F hF
    ordEdge V MW (vm g) i y ↔ ∃ k : A₀, ∃ j : A,
      ChildSupported R M Q G Inc Act z₀ a.val s k.val ∧
      ordEdge R M L (pair R M top k.val) j ∧ i=vm (ck j) ∧ y=vm k := by
  dsimp only
  let V := genericMem B₀ F hF
  let vm := classOf B₀ F hF
  change V (pair V MW i y) (vm g) ↔ _
  have topOnly (p q : A) (h : R (pair R M p q) g.val) : p=top := by
    obtain ⟨x,_,_,h,_,_,_⟩ := (enumRoot_entry R M hG p q).1 h
    exact ((topBucket_entry R M hb p x).1 h).1
  refine (top_root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,z₀] g top ht htop topOnly
    (fun w hw => native_HSCode_child R M Q G I Inc Act g w ⟨top,ht,hw⟩)
    F hF meet (pair V MW i y)).trans ?_
  let mkPair := pairHS R M Q G I Inc Act top ht fixedTop hSupp
  have hPair (j : A) (k : A₀) : vm (mkPair (ck j) k)=pair V MW (vm (ck j)) (vm k) :=
    pairHS_eval R M Q G I Inc Act top ht fixedTop hSupp htop F hF meet MW (ck j) k
  constructor
  · rintro ⟨w,hw,hEval⟩
    obtain ⟨x,j,c,h,hi,hc,he⟩ := (enumRoot_entry R M hG top w.val).1 hw
    have hx := ((topBucket_entry R M hb top x).1 h).2
    let k : A₀ := ⟨x,native_HSCode_child R M Q G I Inc Act a x hx.1⟩
    have ec := check_unique R M hc (literalCheck_exact R M Q G I Inc Act top ht j₀ hj₀ fixedTop j)
    have ew : w=mkPair (ck j) k := Subtype.ext
      (he.trans (congrArg (fun p => pairName R M top p x) ec))
    obtain ⟨e1,e2⟩ := pair_inj V MW (hEval.trans ((congrArg vm ew).trans (hPair j k)))
    exact ⟨k,j,hx,hi,e1,e2⟩
  · rintro ⟨k,j,hk,hi,ei,ey⟩
    refine ⟨mkPair (ck j) k,(enumRoot_entry R M hG top _).2 ?_,?_⟩
    · exact ⟨k.val,j,(ck j).val,(topBucket_entry R M hb top k.val).2 ⟨rfl,hk⟩,hi,
        literalCheck_exact R M Q G I Inc Act top ht j₀ hj₀ fixedTop j,rfl⟩
    · exact (congrArg₂ (pair V MW) ei ey).trans (hPair j k).symm

#print axioms supported_enum_matches
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
