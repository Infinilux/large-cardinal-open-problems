import KYRemark32NativeDC
import KYRemark32At

/-! The parameter-preserving pure formula assembly for a supplied actual critical
lift on the very same short-support model. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF KYGroundModel ZFSyntax OriginalSection3 PortableCheck
open KYForcingNames.Atomic (GenericOver)
open KYGroundModel.PortableMeasure (NamedChoice)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option quotPrecheck false
noncomputable section
universe u
variable {A : Type u} [Countable A] (R : A → A → Prop) (M : WModelOfZF R)
variable {D Cuts B I Inc lam : A} {X : OriginalAction R M D Cuts}
local notation "z" => InternalOmega.zero R M
local notation "ω" => InternalOmega.omega R M
local notation "d" => nativeValues R M X.Q X.G I Inc X.Act
local notation "P" => Cond R nativeLanguage d
local notation "BF" => codeFrame R nativeLanguage d (native_code_laws R M X.Q X.G I Inc X.Act)
local instance : Preorder P := codePreorder R nativeLanguage d (native_code_laws R M X.Q X.G I Inc X.Act)

theorem ShortSystem.pure_remark_at_of_actual_lift
    {K : A} (s : ShortSystem R M X B I Inc lam) (AC : NamedChoice R M)
    (hLam : CodedOrdinal R lam) (ωLam : R ω lam) (small : R lam K)
    (active : ∀ a, R a D → R ω a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a)
    (cut : ∀ δ, R δ Cuts → CodedOrdinal R δ) (cutPos : ∀ δ, R δ Cuts → R z δ)
    (reg : LiteralRegular R M K) (subD : sub R D K)
    (cofinal : ∀ i, R i K → ∃ a, R a D ∧ R i a)
    (F : Set P) (hF : GenericOver (obligations BF) F) (W : WModelOfZF (genericMem BF F hF))
    (meet : ∀ E : A, (∀ p : P, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (L : NativeRankLift (genericMem BF F hF) W (classOf BF F hF
      (literalCheck R M X.Q X.G I Inc X.Act z s.orbit.topCondition z s.seed s.orbit.topFixed K)))
    (compare : L.LiteralCompare) :
    let V := genericMem BF F hF
    let c := fun t => classOf BF F hF (literalCheck R M X.Q X.G I Inc X.Act z
      s.orbit.topCondition z s.seed s.orbit.topFixed t)
    realize V remark32At ![c lam,InternalOmega.omega V W,c K] := by
  let V := genericMem BF F hF
  let ck := literalCheck R M X.Q X.G I Inc X.Act z s.orbit.topCondition z s.seed s.orbit.topFixed
  let c := fun t => classOf BF F hF (ck t)
  have cover := literalCheck_eval_members R M X.Q X.G I Inc X.Act z s.orbit.topCondition s.orbit.topLargest
    z s.seed s.orbit.topFixed F hF meet
  obtain ⟨_,hωLam⟩ := checked_index_ordinal_omega R M V W c cover hLam ωLam
  have smallW : V (c lam) (c K) := (cover K _).2 ⟨lam,small,rfl⟩
  have dc := (s.dependent_choice_below R M AC hLam ωLam F hF W meet).1
  have neg := s.no_measure_choice R M X F hF W active cut cutPos reg
    (fun x hx => reg.1.1.1 x lam hx small) (reg.1.1.1 ω lam ωLam small) subD cofinal meet
  refine L.pureRemark32At compare hωLam smallW dc ?_
  rintro ⟨U,hu,hc⟩
  let η : Fin 3 → _ := extend U ![InternalOmega.omega V W,c K]
  have hU := (PortableMeasure.realize_measure V W 2 0 η).1 hu
  have hC := (InternalZF.PortableGroundUltrapower.realize_choiceAt_any V W 2 0 η).1 hc
  exact neg U hU ((InternalZF.PortableGroundUltrapower.realize_choiceAt_any V W 0 1 ![c K,U]).2 hC)

#print axioms ShortSystem.pure_remark_at_of_actual_lift
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
