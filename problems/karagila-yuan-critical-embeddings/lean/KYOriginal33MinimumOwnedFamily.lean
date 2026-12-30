import KYOriginal33MinimumGenericFast
import KYOriginal31NativeFamily
import KYOriginal33MinimumRankBound

/-! A single actual family, in the original source symmetric model,
whose section at every active stage realizes every ordinal minimum.
This is the source side of the published rank-transfer route. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalOmega
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableCohen PortableCohen.Original31 PortableMove PortableCheck
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 750000
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D Cuts : A} (Y : ExactSystem R M D Cuts)
local notation "z₀" => zero R M
local notation "z₁" => succ R M z₀
local notation "d" => nativeValues R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
local notation "P" => Cond R nativeLanguage d
local notation "BP" => codeFrame R nativeLanguage d (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Preorder P := codePreorder R nativeLanguage d (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local notation "orb" => Y.orbit R M
local notation "rs" => Y.emptySupport R M
local notation "S₀" => Y.action.stageActions R M Y.keyRead Y.supportRead Y.incidenceRead orb
local notation "ck" => literalCheck R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀ (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed

theorem ExactSystem.family_with_all_minima
    (F : Set P) (f : GenericOver (obligations BP) F)
    (W : WModelOfZF (genericMem BP F f))
    (meet : ∀ E : A, (∀ p : P, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) :
    let V := genericMem BP F f
    let val := classOf BP F f
    ∃ B : GenericModel BP F f, ∀ a, V a (val (ck D)) → ∀ b, V b a →
      ∃ x, ordEdge V W B a x ∧ V b x ∧ ∀ c, V c b → ¬ V c x := by
  let V := genericMem BP F f
  let val := classOf BP F f
  let combine := original_meet_supports R M Y.supportRead Y.incidenceRead
  have cover := literalCheck_eval_members R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
    z₀ (Y.orbit R M).topCondition (Y.orbit R M).topLargest z₀ rs (Y.orbit R M).topFixed F f meet
  obtain ⟨B,hB⟩ := exists_native_flatFamily R M Y.action.Q D Y.action.G Y.I Y.Inc Y.action.Act
    z₀ z₀ z₁ S₀ combine F f W meet
  refine ⟨B,?_⟩
  intro a ha b hb
  obtain ⟨a₀,ha₀,rfl⟩ := (cover D a).1 ha
  obtain ⟨b₀,hb₀,rfl⟩ := (cover a₀ b).1 hb
  obtain ⟨ξ,hmin,hNo⟩ := Y.minimum_of_actual_row R M F f meet a₀ b₀ ha₀ hb₀
  let x := val (singleRow R M Y.action.Q D Y.action.G Y.I Y.Inc Y.action.Act z₀ z₀ z₁ S₀ a₀ ha₀ ξ)
  exact ⟨x,(hB _ _).2 ⟨a₀,ha₀,ξ,rfl,rfl⟩,hmin,hNo⟩

theorem ExactSystem.owned_family_with_minima {κ : A} (below : sub R D κ)
    (F : Set P) (f : GenericOver (obligations BP) F)
    (W : WModelOfZF (genericMem BP F f))
    (meet : ∀ E : A, (∀ p : P, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) :
    let V := genericMem BP F f
    let val := classOf BP F f
    ∃ C : GenericModel BP F f,
      sub V (val (ck D)) (val (ck κ)) ∧
      (∀ w, V w C → ∃ a x, w=pair V W a x ∧ V a (val (ck κ)) ∧ sub V x a) ∧
      FiniteRowTransfer.EveryRowMinimum V C (val (ck D)) := by
  let V := genericMem BP F f
  let val := classOf BP F f
  let combine := original_meet_supports R M Y.supportRead Y.incidenceRead
  have cover := literalCheck_eval_members R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
    z₀ (Y.orbit R M).topCondition (Y.orbit R M).topLargest z₀ rs (Y.orbit R M).topFixed F f meet
  obtain ⟨B,hB⟩ := exists_native_flatFamily R M Y.action.Q D Y.action.G Y.I Y.Inc Y.action.Act
    z₀ z₀ z₁ S₀ combine F f W meet
  let ψ : Def V (fun w => ∃ a x, w=pair V W a x) :=
    ⟨0,.ex (.ex (pairAt 2 1 0)),Fin.elim0,fun w => by
      simp only [realize,realize_pairAt_any V W]; rfl⟩
  let C := sep V W B ψ
  have readC (w : GenericModel BP F f) :
      V w C ↔ V w B ∧ ∃ a x, w=pair V W a x := mem_sep V W B ψ w
  have checked (s : A) (hs : R s D) : V (val (ck s)) (val (ck κ)) :=
    (cover κ _).2 ⟨s,below s hs,rfl⟩
  refine ⟨C,?_,?_,?_⟩
  · intro s hs
    obtain ⟨a,ha,rfl⟩ := (cover D s).1 hs
    exact checked a ha
  · intro w hw
    obtain ⟨hwB,a,x,rfl⟩ := (readC w).1 hw
    obtain ⟨s,hs,ξ,rfl,rfl⟩ := (hB a x).1 hwB
    refine ⟨_,_,rfl,checked s hs,?_⟩
    intro b hb
    obtain ⟨δ,hδ,_,rfl⟩ := (Y.actual_row_members R M F f meet s hs ξ b).1 hb
    exact (cover s _).2 ⟨δ,hδ,rfl⟩
  · intro a ha b hb
    obtain ⟨a₀,ha₀,rfl⟩ := (cover D a).1 ha
    obtain ⟨b₀,hb₀,rfl⟩ := (cover a₀ b).1 hb
    obtain ⟨ξ,hmin,hNo⟩ := Y.minimum_of_actual_row R M F f meet a₀ b₀ ha₀ hb₀
    let x := val (singleRow R M Y.action.Q D Y.action.G Y.I Y.Inc Y.action.Act z₀ z₀ z₁ S₀ a₀ ha₀ ξ)
    let a := val (ck a₀)
    have pC : V (pair V W a x) C :=
      (readC _).2 ⟨(hB _ _).2 ⟨a₀,ha₀,ξ,rfl,rfl⟩,a,x,rfl⟩
    exact ⟨x,⟨_,pC,(nativePair_iff_pair V W _ _ _).2 rfl⟩,hmin,hNo⟩

#print axioms ExactSystem.family_with_all_minima
#print axioms ExactSystem.owned_family_with_minima
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
