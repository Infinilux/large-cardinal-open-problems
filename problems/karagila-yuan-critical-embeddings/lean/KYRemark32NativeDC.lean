import KYRemark32NativeOwnership
import KYRemark32NativeModel
import KYRemark32DCEndpoint

/-! Dependent choice and the absence of all measure-choice principles
hold in the same short-support symmetric extension. Criticality
requires the separate lift into the ultrapower-side extension. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF KYGroundModel ZFSyntax PortableMove PortableCheck PortableTrivial
open InternalAtomic.Remark32
open KYForcingNames.Atomic (GenericOver)
open KYGroundModel.PortableMeasure (NamedChoice CompleteMeasure)
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option quotPrecheck false
noncomputable section
universe u
variable {A : Type u} [Countable A] (R : A → A → Prop) (M : WModelOfZF R)
variable {D Cuts B I Inc lam : A} {X : OriginalAction R M D Cuts}
local notation "z" => InternalOmega.zero R M
local notation "ω" => InternalOmega.omega R M
local notation "d" => nativeValues R M X.Q X.G I Inc X.Act
local notation "dO" => ordinaryValues R M X.Q
local notation "P" => Cond R nativeLanguage d
local notation "BO" => codeFrame R nativeLanguage dO (ordinaryLaws R M X.Q)
local notation "BF" => codeFrame R nativeLanguage d (native_code_laws R M X.Q X.G I Inc X.Act)
local instance : Preorder P := codePreorder R nativeLanguage d (native_code_laws R M X.Q X.G I Inc X.Act)
local instance : Preorder (Cond R nativeLanguage dO) := codePreorder R nativeLanguage dO (ordinaryLaws R M X.Q)

theorem ShortSystem.dependent_choice_below
    (s : ShortSystem R M X B I Inc lam)
    (AC : NamedChoice R M) (hLam : CodedOrdinal R lam) (hω : R ω lam)
    (F : Set P) (hF : GenericOver (obligations BF) F)
    (W : WModelOfZF (genericMem BF F hF))
    (meet : ∀ E : A, (∀ p : P, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) :
    let V := genericMem BF F hF
    let lamW := classOf BF F hF (literalCheck R M X.Q X.G I Inc X.Act z s.orbit.topCondition
      z s.seed s.orbit.topFixed lam)
    realize V (dcBelowAt (0 : Fin 1)) (fun _ => lamW) ∧ realize V countableChoiceSentence Fin.elim0 := by
  let V := genericMem BF F hF
  let ck := literalCheck R M X.Q X.G I Inc X.Act z s.orbit.topCondition z s.seed s.orbit.topFixed
  let val := classOf BF F hF
  let FO := ordinaryFilter R M X.Q X.G I Inc X.Act F
  let fo := ordinaryFilter_generic R M X.Q X.G I Inc X.Act hF meet
  let S := genericMem BO FO fo
  let N := ordinary_generic_ZF_of_top R M X.Q s.orbit.topCondition s.orbit.topLargest FO fo
  let e := ordinaryEndExtension R M X.Q X.G I Inc X.Act F hF fo meet
  let meets := ordinaryFilter_meet R M X.Q X.G I Inc X.Act meet
  have NamedO : NamedChoice S N := ordinary_namedChoice_of_top R M X.Q
    s.orbit.topCondition s.orbit.topLargest FO fo meets N AC
  have cover := literalCheck_eval_members R M X.Q X.G I Inc X.Act z s.orbit.topCondition s.orbit.topLargest
    z s.seed s.orbit.topFixed F hF meet
  obtain ⟨oLam,wLam⟩ := checked_index_ordinal_omega R M V W (fun a => val (ck a)) cover hLam hω
  change realize V (dcBelowAt (0 : Fin 1)) (fun _ => val (ck lam)) ∧
    realize V countableChoiceSentence Fin.elim0
  refine e.dcBelowAt_and_AComega_of_short_function_ownership V W S N oLam wLam NamedO ?_
  intro i hi
  obtain ⟨μ,hμ,rfl⟩ := (cover lam i).1 hi
  have closed : CodedClosedThrough R M μ X.Q := by
    intro a H ha
    rcases ha with ha|rfl
    · exact s.closed a H (hLam.1 a μ ha hμ)
    · exact s.closed a H hμ
  exact native_owns_short_functions R M X.Q X.G I Inc X.Act F hF fo W N meet AC
    s.orbit.topCondition s.orbit.topLargest s.orbit.topFixed s.meet s.seed
    (CodedOrdinal.member R M hLam hμ) closed (s.complete μ hμ)

theorem ShortSystem.dc_and_no_measure_choice_in_same_model {K : A}
    (s : ShortSystem R M X B I Inc lam) (AC : NamedChoice R M)
    (hLam : CodedOrdinal R lam) (ωLam : R ω lam)
    (active : ∀ a, R a D → R ω a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a)
    (cut : ∀ δ, R δ Cuts → CodedOrdinal R δ) (cutPos : ∀ δ, R δ Cuts → R z δ)
    (reg : LiteralRegular R M K) (small : sub R lam K) (hω : R ω K) (subD : sub R D K)
    (cofinal : ∀ i, R i K → ∃ a, R a D ∧ R i a) :
    ∃ (F : Set P) (hF : GenericOver (obligations BF) F)
      (W : WModelOfZF (genericMem BF F hF)),
      let V := genericMem BF F hF
      let c := fun t => classOf BF F hF (literalCheck R M X.Q X.G I Inc X.Act z s.orbit.topCondition
        z s.seed s.orbit.topFixed t)
      (realize V (dcBelowAt (0 : Fin 1)) (fun _ => c lam) ∧ realize V countableChoiceSentence Fin.elim0) ∧
      ∀ U, CompleteMeasure V W (c K) U →
        ¬ realize V (UltrapowerChoiceSentence.choiceAt (0 : Fin 2) 1) ![c K,U] := by
  obtain ⟨F,hF,W,_,meet⟩ := s.head_model_exists R M cut cutPos active
  exact ⟨F,hF,W,s.dependent_choice_below R M AC hLam ωLam F hF W meet,
    s.no_measure_choice R M X F hF W active cut cutPos reg small hω subD cofinal meet⟩

#print axioms ShortSystem.dependent_choice_below
#print axioms ShortSystem.dc_and_no_measure_choice_in_same_model
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
