import KYCor26MeasureChoice
import KYCor26LiteralBucket
import KYPortableBucketChoice

/-! An actual table of witnesses below a given condition, labelled by
the support of the witness. There is no need for a symmetric sequence
enumerating the supports themselves. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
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
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨Laws⟩
variable (ht : R top Q) (j₀ : A) (hj₀ : R j₀ I)
variable (fixedTop : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
local notation "ck" => literalCheck R M Q G I Inc Act top ht j₀ hj₀ fixedTop

open PortableMeasure

theorem small_native_measure_choice {K U δ J : A}
    (AC : NamedChoice R M) (hU : CompleteMeasure R M K U) (hδ : R δ K)
    (num : CodedInjection R M (product R M Q I) δ J)
    (htop : ∀ p, R p Q → le R p top) (hSupp : PortableSlice.MeetSupports R M G I Inc)
    (through : ∀ p : P₀, ∃ F : Set P₀, p∈F ∧ ∃ f : GenericOver (obligations B₀) F,
      GroundDenseMeeting R M Q G I Inc Act F ∧ WModelOfZF (genericMem B₀ F f))
    (F : Set P₀) (f : GenericOver (obligations B₀) F)
    (meet : GroundDenseMeeting R M Q G I Inc Act F)
    (W : WModelOfZF (genericMem B₀ F f)) (U' : GenericModel B₀ F f)
    (hExt : ∀ b, R b U → genericMem B₀ F f (classOf B₀ F f (ck b)) U') :
    realize (genericMem B₀ F f) (UltrapowerChoiceSentence.choiceAt 0 1)
      ![classOf B₀ F f (ck K),U'] := by
  let V := genericMem B₀ F f
  let val := classOf B₀ F f
  apply (PortableGroundUltrapower.realize_choiceAt_any V W 0 1 ![val (ck K),U']).2
  intro L total
  obtain ⟨name,e⟩ := Quotient.exists_rep L
  change val name=L at e
  subst L
  obtain ⟨D,pool⟩ := PortableBucket.exists_desc_pool R M Q name.val
  obtain ⟨B,m,hB,hm,cover⟩ := small_native_supported_on_large R M Q G I Inc Act top ht j₀ hj₀ fixedTop
    hU hδ num htop through F f meet W name pool total
  obtain ⟨O,g,X,hO,hg,hX,onto⟩ := actual_literal_bucket_enumeration R M Q G I Inc Act
    top ht htop j₀ hj₀ fixedTop hSupp F f meet W AC D m hm
  have en : InternalZF.PortableBucket.Enumeration V W X O g :=
    ⟨hO,fun y => ⟨onto y,fun ⟨i,_,hi⟩ => (edge_read V W hg hi).2⟩,
      fun i _ => hg.single i⟩
  obtain ⟨g',hg',subL⟩ := InternalZF.PortableBucket.exists_owned_partial_selection V W en
    (s:=val (ck B)) (L:=val name) (fun i hi => by
      obtain ⟨y,hDy,hfix,he⟩ := cover i hi
      exact ⟨val y,(hX _).2 ⟨y,⟨hDy,
        (PortableSlice.native_iff_closedHS R M Q G I Inc Act y.val).1 y.property,hfix⟩,rfl⟩,he⟩)
  exact ⟨val (ck B),hExt B hB,X,g',⟨hg'.total,hg'.entries,hg'.single⟩,subL⟩

#print axioms small_native_measure_choice
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
