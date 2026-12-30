import KYOriginal31Negative
import KYOriginal31Geometry
import KYOriginalUChoiceSyntax

/-! Parse the literal Spector choice sentence in an arbitrary ZF model,
and use the original cofinal-family construction to refute it for every
actual measure in the source symmetric extension. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos InternalSeed KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.PortableMeasure
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1000000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def RelChoiceAny (K U : A) : Prop :=
  ∀ L, (∀ i, R i K → ∃ x, ordEdge R M L i x) →
    ∃ d, R d U ∧ ∃ B f, FunctionCode R M f d B ∧ sub R f L

theorem realize_choiceAt_any {n} (K U : Fin n) (ρ : Fin n → A) :
    realize R (UltrapowerChoiceSentence.choiceAt K U) ρ ↔ RelChoiceAny R M (ρ K) (ρ U) := by
  refine (realizes_choice R M K U ρ).trans ⟨?_,?_⟩
  · intro h L hL
    obtain ⟨s,hs,t,g,hG,hsub⟩ := h L hL
    exact ⟨s,hs,t,g,⟨hG.total,hG.entries,hG.single⟩,hsub⟩
  · intro h L hL
    obtain ⟨s,hs,t,g,hG,hsub⟩ := h L hL
    exact ⟨s,hs,t,g,⟨hG.total,hG.entries,hG.single⟩,hsub⟩

theorem uChoice_of_relChoiceAny {K U : A} (hU : CompleteMeasure R M K U)
    (h : RelChoiceAny R M K U) : UChoice (measure R M K hU) := by
  rintro X ⟨L,hL⟩ hTotal
  have total (i : A) (hi : R i K) : ∃ x, ordEdge R M L i x := by
    obtain ⟨x,hx⟩ := hTotal ⟨i,hi⟩
    exact ⟨x,(graphCode_edges R M K hL ⟨i,hi⟩ x).2 hx⟩
  obtain ⟨d,hd,B,f,hf,hfL⟩ := h L total
  have hsub := (hU.proper.2 d hd).1
  let P : Index R K → Prop := fun i => R i.val d
  let G : Index R K → A → Prop := fun i x => ordEdge R M f i.val x
  have graph : GraphCode R M K G f := by
    intro z
    constructor
    · intro hz
      obtain ⟨i,x,hi,_,e⟩ := hf.entries z hz
      exact ⟨⟨i,hsub i hi⟩,x,e,by
        change R (pair R M i x) f
        rw [← e]
        exact hz⟩
    · rintro ⟨i,x,rfl,h⟩
      exact h
  refine ⟨P,G,⟨d,hsub,fun _ => Iff.rfl⟩,⟨d,hd,hsub,fun _ => Iff.rfl⟩,⟨f,graph⟩,?_,?_⟩
  · intro i hi
    obtain ⟨x,_,hx⟩ := hf.total i.val hi
    exact ⟨x,hx,fun y hy => hf.single i.val y x hy hx⟩
  · intro i x hx
    obtain ⟨j,y,hj,_,e⟩ := hf.entries _ hx
    obtain ⟨ex,_⟩ := pair_inj R M e
    refine ⟨?_,(graphCode_edges R M K hL i x).1 (hfL _ hx)⟩
    change R i.val d
    exact ex.symm ▸ hj

#print axioms realize_choiceAt_any
#print axioms uChoice_of_relChoiceAny
end
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer
open PortableGroundUltrapower PortableMove PortableCheck PortableCohen.Original31
open KYGroundModel.PortableMeasure (CompleteMeasure)
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D Cuts : A} (X : OriginalAction R M D Cuts)
variable {I Inc : A}
local notation "z₀" => InternalOmega.zero R M
local notation "z₁" => InternalOmega.succ R M z₀
local notation "Ω" => InternalOmega.omega R M
local notation "d" => nativeValues R M X.Q X.G I Inc X.Act
local notation "P₀" => Cond R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M X.Q X.G I Inc X.Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M X.Q X.G I Inc X.Act)
theorem OriginalAction.no_measure_choiceAt {B K : A}
    (orbit : OrbitAction R M X.Q X.G I Inc X.Act z₀) (seed : R z₀ I)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (W : WModelOfZF (genericMem B₀ F hF))
    (keys : RowKeyPool R M D B) (hI : ∀ e, R e I ↔ FiniteSupport R M B e)
    (inc : OriginalIncidence R M I X.G Inc)
    (active : ∀ a, R a D → R Ω a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a)
    (cut : ∀ δ, R δ Cuts → CodedOrdinal R δ) (cutPos : ∀ δ, R δ Cuts → R z₀ δ)
    (hκ : CodedOrdinal R K) (hKne : ∃ b, R b K) (subD : sub R D K)
    (strictCofinal : ∀ i, R i K → ∃ a, R a D ∧ R i a)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (hK : CodedInitial (genericMem B₀ F hF) W (classOf B₀ F hF (literalCheck R M X.Q X.G I Inc X.Act z₀ orbit.topCondition z₀ seed orbit.topFixed K)))
    (hω : genericMem B₀ F hF (InternalOmega.omega (genericMem B₀ F hF) W) (classOf B₀ F hF (literalCheck R M X.Q X.G I Inc X.Act z₀ orbit.topCondition z₀ seed orbit.topFixed K))) :
    ∀ U, CompleteMeasure (genericMem B₀ F hF) W (classOf B₀ F hF (literalCheck R M X.Q X.G I Inc X.Act z₀ orbit.topCondition z₀ seed orbit.topFixed K)) U →
      ¬ realize (genericMem B₀ F hF) (UltrapowerChoiceSentence.choiceAt (0 : Fin 2) 1) ![classOf B₀ F hF (literalCheck R M X.Q X.G I Inc X.Act z₀ orbit.topCondition z₀ seed orbit.topFixed K),U] := by
  let V := genericMem B₀ F hF
  let val := classOf B₀ F hF
  let ck := literalCheck R M X.Q X.G I Inc X.Act z₀ orbit.topCondition z₀ seed orbit.topFixed
  let S := X.stageActions R M keys hI inc orbit
  have swap := X.canonical_swap_laws R M keys hI inc orbit active cut cutPos hκ hKne subD
  let hCombine := original_meet_supports R M hI inc
  let H := X.literalLaws R M I Inc orbit.conjugate
  have rowsNonempty (a : A) (ha : R a D) : R z₀ a :=
    (active a ha).2.1.1.1 z₀ Ω (InternalOmega.omega_inductive R M).1 (active a ha).1
  have neg := no_elementary_measure_ultrapower_of_original_geometry
    R M X.Q D X.G I Inc X.Act z₀ z₀ z₁ S F hF W swap H hCombine strictCofinal rowsNonempty meet hK hω
  intro U hU hChoice
  have choice := uChoice_of_relChoiceAny V W hU ((realize_choiceAt_any V W 0 1 _).1 hChoice)
  exact neg U hU ((spector_theorem_2_5 V W (val (ck K)) (measure V W (val (ck K)) hU)).1.2 choice)

#print axioms OriginalAction.no_measure_choiceAt
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

