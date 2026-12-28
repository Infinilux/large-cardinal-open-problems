import KYOriginal33FiniteRowName

/-! A finite support's labels can be read by an actual hereditarily
symmetric partial graph, using any ground numbered injection on the
support. The numbering is already a set in the ground. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalOmega InternalFoundation
open KYGroundModel ZFSyntax GroundHS GroundDischarge
open PortableCohen PortableCohen.Original31 PortableMove PortableCheck
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => zero R M
local notation "z₁" => succ R M z₀
variable {D Cuts : A} (Y : ExactSystem R M D Cuts)
local notation "d" => nativeValues R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
local notation "L" => nativeLanguage
local notation "P" => Cond R L d
local notation "Af" => HSCode R L d
local notation "BP" => codeFrame R L d (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Preorder P := codePreorder R L d (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Y.action.Q (canonicalTags R M) ![Y.action.G,Y.I,Y.Inc,Y.action.Act,z₀])) :=
  ⟨native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act⟩
local notation "orb" => Y.orbit R M
local notation "rs" => Y.emptySupport R M
local notation "S₀" => Y.action.stageActions R M Y.keyRead Y.supportRead Y.incidenceRead orb
local notation "ck" => literalCheck R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀
  (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed
local notation "row" => singleRow R M Y.action.Q D Y.action.G Y.I Y.Inc Y.action.Act z₀ z₀ z₁ S₀
local notation "join" => PortableSlice.pairHS R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀
  (Y.orbit R M).topCondition (Y.orbit R M).topFixed Y.commonSupport

theorem ExactSystem.numbered_fixed_row_graph {a m n G : A} (ha : R a D) (hm : R m Y.I)
    (labels : CodedInjection R M m n G)
    (F : Set P) (hF : GenericOver (obligations BP) F)
    (W : WModelOfZF (genericMem BP F hF))
    (meet : ∀ y : A, (∀ p : P, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y) :
    let V := genericMem BP F hF
    let val := classOf BP F hF
    ∃ B : GenericModel BP F hF, ∀ j x,
      ordEdge V W B j x ↔ ∃ (ξ : {s : A // R s a}) (l : A),
        R (pair R M a ξ.val) m ∧ ordEdge R M G (pair R M a ξ.val) l ∧
          j=val (ck l) ∧ x=val (row a ha ξ) := by
  let V := genericMem BP F hF
  let val := classOf BP F hF
  let top := (Y.orbit R M).topCondition
  obtain ⟨name,read⟩ := Y.numbered_fixed_row_name R M ha hm labels
  have eval (l : A) (ξ : {s : A // R s a}) :
      val (join (ck l) (row a ha ξ)) = pair V W (val (ck l)) (val (row a ha ξ)) :=
    PortableSlice.pairHS_eval R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀
      top (Y.orbit R M).topFixed Y.commonSupport (Y.orbit R M).topLargest F hF meet W (ck l) (row a ha ξ)
  refine ⟨val name,fun j x => (top_root_eval_atomic_ground R M nativeHSGuard Y.action.Q
    (canonicalTags R M) ![Y.action.G,Y.I,Y.Inc,Y.action.Act,z₀] name z₀ top (Y.orbit R M).topLargest
      (fun p y h => ((read p y).1 h).1)
      (fun y h => native_HSCode_child R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
        name y ⟨z₀,top,h⟩)
      F hF meet (pair V W j x)).trans ⟨?_,?_⟩⟩
  · rintro ⟨b,hb,e⟩
    obtain ⟨_,ξ,l,hx,hl,he⟩ := (read z₀ b.val).1 hb
    exact ⟨ξ,l,hx,hl,pair_inj V W (e.trans ((congrArg val (Subtype.ext he)).trans (eval l ξ)))⟩
  · rintro ⟨ξ,l,hx,hl,rfl,rfl⟩
    exact ⟨join (ck l) (row a ha ξ),(read z₀ _).2 ⟨rfl,ξ,l,hx,hl,rfl⟩,(eval l ξ).symm⟩

#print axioms ExactSystem.numbered_fixed_row_graph
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
