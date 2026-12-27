import KYPriorMeasurePushforward

set_option Elab.async false
set_option maxHeartbeats 750000

/-! An internally κ-complete nonprincipal ultrafilter on a prior-model
uncountable ordinal normalizes inside the same model on the same
ordinal, with exact formula realization in that transitive model. -/
namespace KYGroundModel.PriorNormalizeMeasure
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open UltrapowerSentence GlobalUltrapowerSentence GroundRelationRecursion
open PriorGroundUltrapower (GroundWellOrdering)
open PriorMeasureTraces PriorLeastUnbounded PriorMeasurePushforward
open PriorWeakMeasureWF
open ActualPriorGroundCollapse (ground_graphJoin)
open WBaseClosure (modelSep)
open CriticalSentenceParts (GraphFunction)
open KYFinalRank (ωSet)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P}
local notation "T" => GroundType C

theorem compose_on (M : GroundModelZF C) {K F G : T}
    (hF : GraphFunction F.val K.val K.val) (hG : GraphFunction G.val K.val K.val) :
    ∃ H : T, GraphFunction H.val K.val K.val ∧ ∀ i y : T, i.val ∈ K.val → y.val ∈ K.val →
      (Edge C H i y ↔ ∃ z : T, Edge C F i z ∧ Edge C G z y) := by
  obtain ⟨H,hH⟩ := ground_graphJoin C M K K F G false
  have exactH (w : ZFSet.{u}) : w ∈ H.val ↔ ∃ i ∈ K.val, ∃ y ∈ K.val,
      w = ZFSet.pair i y ∧ ∃ z, ZFSet.pair i z ∈ F.val ∧ ZFSet.pair z y ∈ G.val := by
    simpa only [Bool.false_eq_true,ite_false] using hH w
  refine ⟨H,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨z,hz,he⟩ := hF.total i hi
    obtain ⟨y,hy,h'⟩ := hG.total z hz
    exact ⟨y,hy,(exactH _).2 ⟨i,hi,y,hy,rfl,z,he,h'⟩⟩
  · intro p hp
    obtain ⟨i,hi,y,hy,e,_⟩ := (exactH p).1 hp
    exact ⟨i,hi,y,hy,e⟩
  · intro i x y hx hy
    obtain ⟨a,_,b,_,e,z,he,hxz⟩ := (exactH _).1 hx
    obtain ⟨a',_,b',_,e',z',he',hyz⟩ := (exactH _).1 hy
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 e
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 e'
    have ez : z=z' := hF.single _ _ _ he he'
    exact hG.single _ _ _ hxz (ez.symm ▸ hyz)
  · intro i y hi hy
    change ZFSet.pair i.val y.val ∈ H.val ↔ _
    rw [exactH]
    constructor
    · rintro ⟨a,_,b,_,e,z,he,h'z⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 e
      exact ⟨⟨z,(pair_components_ground C F.property he).2⟩,he,h'z⟩
    · rintro ⟨z,he,h'z⟩
      exact ⟨i.val,hi,y.val,hy,rfl,z.val,he,h'z⟩

theorem normal_of_minimal_push (M : GroundModelZF C) {K U F V : T}
    (hKo : K.val.IsOrdinal) (hU : MeasureOn C K U) (hF : GraphFunction F.val K.val K.val)
    (hUF : Unbounded K U F)
    (hLeast : ∀ G : T, GraphFunction G.val K.val K.val → LargeComparison C true K U G F → ¬ Unbounded K U G)
    (hV : IsPush K U F V) : NormalOn C K V := by
  obtain ⟨hPr,hUp,hInter,hUltra,hNon,hComp⟩ := pushforward_measure M hU hF hUF hV
  refine ⟨hPr,hUp,hInter,hUltra,hNon,hComp,?_⟩
  intro G hG S hS hReg
  obtain ⟨H,hH,hCompose⟩ := compose_on M hF hG
  have hCmp : LargeComparison C true K U H F := by
    obtain ⟨A,hA⟩ := exists_trace M K (pointAt true 0 1 2) (vec2 H F)
    have ha : IsTrace K A (fun i => Point C true i H F) :=
      fun i => (hA i).trans (Iff.rfl.and (realize_pointAt C M true 0 1 2 (vec3 i H F)))
    apply large_mono hU ((hV S).1 hS).2 ha
    intro i hi hs
    obtain ⟨y,hy,hiy⟩ := exact_at_point hF hi
    obtain ⟨x,hx,hyx⟩ := exact_at_point hG hy
    have hyS := (preimage_read hF hiy).1 hs
    have reg := hReg y hyS x hyx
    exact ⟨x,y,(hCompose i x hi hx).2 ⟨y,hiy,hyx⟩,hiy,reg⟩
  obtain ⟨b,hb,hConstant⟩ := non_unbounded_ground_graph_constant M hKo hU hH (hLeast H hH hCmp)
  obtain ⟨B,hh⟩ := modelSep (n:=2) C M (pairMemAt 1 0 2) (vec2 G b) K
  have hB : IsTrace K B (fun y => Edge C G y b) := fun y =>
    (hh y).trans (Iff.rfl.and (realize_pairMemAt C M 1 0 2 (vec3 y G b)))
  refine ⟨b,hb,B,(hV B).2 ⟨trace_subset hB,?_⟩,hB⟩
  refine large_congr hConstant (fun i hi => ?_)
  obtain ⟨y,hy,hiy⟩ := exact_at_point hF hi
  rw [preimage_read hF hiy,hB y]
  constructor
  · intro h
    obtain ⟨z,hz,hzb⟩ := (hCompose i b hi hb).1 h
    have e : z=y := Subtype.ext (hF.single _ _ _ hz hiy)
    exact ⟨hy,e ▸ hzb⟩
  · rintro ⟨_,hyb⟩
    exact (hCompose i b hi hb).2 ⟨y,hiy,hyb⟩

/-- Native measure normalization: the same actual prior ground and literal
ordinal carry the normal pushforward. Neither ambient uncountability,
ambient completeness, nor an ambient measure assumption is used. -/
theorem normalize_prior_measure (M : GroundModelZF C) (AC : GroundWellOrdering C)
    (Ω K U : T) (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hKo : K.val.IsOrdinal)
    (hU : MeasureOn C K U) :
    ∃ F V : T, GraphFunction F.val K.val K.val ∧ IsPush K U F V ∧ NormalOn C K V := by
  obtain ⟨F,hF,hUnbounded,hLeast⟩ := least_unbounded_ground_graph M AC Ω K U hΩ hΩK hKo hU
  obtain ⟨V,hV⟩ := actual_pushforward M K U F
  exact ⟨F,V,hF,hV,normal_of_minimal_push M hKo hU hF hUnbounded hLeast hV⟩

theorem prior_plain_measure_iff_normal (M : GroundModelZF C) (AC : GroundWellOrdering C)
    (Ω K : T) (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hKo : K.val.IsOrdinal) :
    (∃ U : T, MeasureOn C K U) ↔ ∃ U : T, NormalOn C K U := by
  constructor
  · rintro ⟨U,hU⟩
    obtain ⟨_,V,_,_,hV⟩ := normalize_prior_measure M AC Ω K U hΩ hΩK hKo hU
    exact ⟨V,hV⟩
  · rintro ⟨U,hU⟩
    exact ⟨U,measure_of_normal C hU⟩

/-- Exact one-free-variable pure membership sentence comparison in
the supplied actual transitive prior model. This is not itself a
syntactic ZFC derivation for arbitrary nonstandard models. -/
theorem realize_prior_plain_measure_iff_normal (M : GroundModelZF C) (AC : GroundWellOrdering C)
    (Ω K : T) (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hKo : K.val.IsOrdinal) :
    realize GroundMem (.ex (measureAt 1 0)) (extend K emptyEnv) ↔
      realize GroundMem (.ex (normalMeasureAt 1 0)) (extend K emptyEnv) := by
  simp only [realize,realize_measureAt C M,realize_normalMeasureAt C M]
  exact prior_plain_measure_iff_normal M AC Ω K hΩ hΩK hKo

#print axioms normalize_prior_measure
#print axioms prior_plain_measure_iff_normal
#print axioms realize_prior_plain_measure_iff_normal
end KYGroundModel.PriorNormalizeMeasure

