import KYPortableBoundedGroundUltraCompatibility

/-! A ground model of ZFC satisfies the original U-choice
clause for the actual measure and hence the chart certificate. All
selected graphs are model-owned Separation results; no ambient
selection graph is admitted by assumption. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (CompleteMeasure NamedChoice Graph)
open KYGroundModel.UltrapowerChoiceSentence (choiceAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1150000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem actual_ground_choiceFor {K U : A} (AC : NamedChoice R M)
    (hU : CompleteMeasure R M K U) : PortableCandidate.ChoiceFor R M K U := by
  intro L hTotal
  let B := sUnion R M (sUnion R M L)
  let ψ : Def R (fun z => R z L) := ⟨1,.mem 0 1,fun _ => L,fun _ => Iff.rfl⟩
  let D := sep R M (product R M K B) ψ
  have hD (z : A) : R z D ↔ R z (product R M K B) ∧ R z L := mem_sep R M _ _ _
  let X (i : Index R K) (y : A) := ordEdge R M L i.val y
  have hX : GraphCode R M K X D := by
    intro z
    refine (hD z).trans ⟨?_,?_⟩
    · rintro ⟨hprod,hL⟩
      obtain ⟨i,y,hi,_,rfl⟩ := (mem_product R M K B z).1 hprod
      exact ⟨⟨i,hi⟩,y,rfl,hL⟩
    · rintro ⟨i,y,rfl,hL⟩
      exact ⟨(pair_mem_product R M K B i.val y).2 ⟨i.property,second_mem_doubleUnion R M hL⟩,hL⟩
  obtain ⟨W,G,hG,hLeast⟩ := choiceGraph R M K AC hX (fun i => hTotal i.val i.property)
  have inL (i : Index R K) (y : A) (h : LeastRow R M D W i.val y) : X i y :=
    (graphCode_edges R M K hX i y).1 h.1
  refine ⟨K,hU.proper.1,B,G,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨y,hy,_⟩ := hLeast ⟨i,hi⟩
    exact ⟨y,second_mem_doubleUnion R M (inL ⟨i,hi⟩ y hy),
      (graphCode_edges R M K hG ⟨i,hi⟩ y).2 hy⟩
  · intro z hz
    obtain ⟨i,y,e,h⟩ := (hG z).1 hz
    exact ⟨i.val,y,i.property,second_mem_doubleUnion R M (inL i y h),e⟩
  · intro i y z hy hz
    obtain ⟨j,p,e,h⟩ := (hG _).1 hy
    obtain ⟨hij,rfl⟩ := pair_inj R M e
    have hy' := (graphCode_edges R M K hG j y).1 (hij ▸ hy)
    have hz' := (graphCode_edges R M K hG j z).1 (hij ▸ hz)
    obtain ⟨w,_,hu⟩ := hLeast j
    exact (hu y hy').trans (hu z hz').symm
  · intro z hz
    obtain ⟨i,y,e,h⟩ := (hG z).1 hz
    exact e.symm ▸ (inL i y h)

theorem realize_actual_ground_choiceFor {n} (k u : Fin n) (ρ : Fin n → A)
    (hU : CompleteMeasure R M (ρ k) (ρ u)) (AC : NamedChoice R M) :
    realize R (choiceAt k u) ρ :=
  (PortableCandidate.realize_choiceFor R M k u ρ).2 (actual_ground_choiceFor R M AC hU)

theorem actual_ground_candidate_certificate {K U : A} (AC : NamedChoice R M)
    (hU : CompleteMeasure R M K U) (hωK : R (InternalOmega.omega R M) K) :
    PortableCandidate.Certificate R M K U :=
  ⟨⟨hU.proper,hU.upward,hU.inter,hU.ultra⟩,actual_ground_choiceFor R M AC hU,
    actual_portable_charts R M hU AC hωK,actual_portable_compatibility R M hU AC hωK⟩

#print axioms actual_ground_choiceFor
#print axioms actual_ground_candidate_certificate
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

