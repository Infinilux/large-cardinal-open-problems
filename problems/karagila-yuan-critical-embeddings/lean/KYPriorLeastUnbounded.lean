import KYPriorMeasureTraces
import KYPriorInternalInjectionArithmetic

set_option Elab.async false
set_option maxHeartbeats 650000

/-! A genuinely owned least unbounded class, and collapse of bounded
graphs to a constant almost everywhere. Native successor cutoffs
are not assumed: the endpoint is removed separately. -/
namespace KYGroundModel.PriorLeastUnbounded
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open GroundRelationRecursion UltrapowerSentence GlobalUltrapowerSentence
open PriorMeasureTraces PriorWeakMeasureWF
open CriticalSentenceParts (GraphFunction)
open PriorGroundUltrapower (GroundWellOrdering)
open WBaseClosure (modelSep)
open KYFinalRank (ωSet)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P}
local notation "T" => GroundType C

def Above (f b i : T) : Prop :=
  ∃ y : T, Edge C f i y ∧ b.val ∈ y.val

def Unbounded (K U f : T) : Prop :=
  ∀ b : T, b.val ∈ K.val → Large K U (Above f b)

def aboveAt {n : ℕ} (i b f : Fin n) : Formula n :=
  .ex ((pairMemAt f.succ i.succ 0).and (.mem b.succ 0))

theorem realize_aboveAt (M : GroundModelZF C) {n : ℕ} (i b f : Fin n) (env : Fin n → T) :
    realize GroundMem (aboveAt i b f) env ↔ Above (env f) (env b) (env i) := by
  simp only [aboveAt,Above,Edge,realize,realize_pairMemAt C M]
  rfl

def unboundedAt {n : ℕ} (K U f : Fin n) : Formula n :=
  boundedAll K (boundedEx U.succ (traceAt K.succ.succ 0 (aboveAt 0 2 f.succ.succ.succ)))

theorem realize_unboundedAt (M : GroundModelZF C) {n : ℕ}
    (K U f : Fin n) (env : Fin n → T) :
    realize GroundMem (unboundedAt K U f) env ↔ Unbounded (env K) (env U) (env f) := by
  simp only [unboundedAt,Unbounded,Large,IsTrace,realize_boundedAll C,
    realize_boundedEx C,realize_traceAt C,realize_aboveAt M]
  rfl

theorem large_tail (M : GroundModelZF C) {K U b : T} (hKo : K.val.IsOrdinal)
    (hU : MeasureOn C K U) (hb : b.val ∈ K.val) :
    Large K U (fun i => b.val ∈ i.val) := by
  have h1 : Large K U (fun i => ∀ j : T, j.val ∈ b.val → i ≠ j) := by
    apply large_bounded_all M hU hb (Formula.not (.eq 0 1)) emptyEnv
    intro j hj
    exact hU.2.2.2.2.1 j (hKo.mem_trans hj hb)
  have h2 : Large K U (fun i => i ≠ b) := hU.2.2.2.2.1 b hb
  have h := large_and hU h1 h2
  obtain ⟨S,hS⟩ := exists_trace M K (.mem 1 0) (extend b emptyEnv)
  apply large_mono hU h hS
  rintro i hi ⟨avoid,ne⟩
  change b.val ∈ i.val
  rcases ZFSet.IsOrdinal.mem_trichotomous (hKo.mem hi) (hKo.mem hb) with lt|eq|gt
  · exact (avoid i lt rfl).elim
  · exact (ne (Subtype.ext eq)).elim
  · exact gt

theorem actual_identity_graph (M : GroundModelZF C) (K : T) :
    ∃ I : T, GraphFunction I.val K.val K.val ∧
      ∀ i y : T, Edge C I i y ↔ i.val ∈ K.val ∧ i=y := by
  let φ : Formula 1 := .ex (pairAt 1 0 0)
  have semantics (z i y : T) (he : z.val = ZFSet.pair i.val y.val) :
      realize GroundMem φ (extend z emptyEnv) ↔ i=y := by
    simp only [φ,realize,ground_realize_pairAt C M]
    change (∃ a : T, z.val = ZFSet.pair a.val a.val) ↔ _
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨hi,hy⟩ := ZFSet.pair_inj.1 (he.symm.trans ha)
      exact Subtype.ext (hi.trans hy.symm)
    · rintro rfl
      exact ⟨i,he⟩
  obtain ⟨I,hI,hRead⟩ := PriorInternalInjection.injection_of_bounded_formula C M K K φ emptyEnv
    (fun i y : T => i=y) semantics (fun i hi => ⟨i,hi,rfl⟩)
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.symm.trans h₂) (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂.symm)
  refine ⟨I,hI.1,fun i y => ?_⟩
  change ZFSet.pair i.val y.val ∈ I.val ↔ _
  rw [hRead i y]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun ⟨hi,e⟩ => ⟨hi,e ▸ hi,e⟩⟩

theorem least_unbounded_ground_graph (M : GroundModelZF C) (AC : GroundWellOrdering C)
    (Ω K U : T) (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hKo : K.val.IsOrdinal)
    (hU : MeasureOn C K U) :
    ∃ f : T, GraphFunction f.val K.val K.val ∧ Unbounded K U f ∧
      ∀ g : T, GraphFunction g.val K.val K.val → LargeComparison C true K U g f → ¬Unbounded K U g := by
  obtain ⟨D,R,hD,hR,hWF⟩ := weak_function_pool_wellfounded C M AC Ω K U hΩ hΩK hU
  obtain ⟨I,hI,hId⟩ := actual_identity_graph M K
  have hUI : Unbounded K U I := by
    intro b hb
    refine large_congr (large_tail M hKo hU hb) (fun i hi => ?_)
    constructor
    · exact fun h => ⟨i,(hId i i).2 ⟨hi,rfl⟩,h⟩
    · rintro ⟨y,hy,ht⟩
      exact ((hId i y).1 hy).2.symm ▸ ht
  obtain ⟨S,hS⟩ := modelSep (n:=2) C M (unboundedAt 1 2 0) (vec2 K U) D
  have hRead (f : T) : f.val ∈ S.val ↔ f.val ∈ D.val ∧ Unbounded K U f :=
    (hS f).trans (Iff.rfl.and (realize_unboundedAt M 1 2 0 (vec3 f K U)))
  have hSD : S.val ⊆ D.val := fun z hz => ((hRead ⟨z,C.transitive hz S.property⟩).1 hz).1
  obtain ⟨f,hf,hmin⟩ := hWF S hSD ⟨I,(hRead I).2 ⟨(hD I).2 hI,hUI⟩⟩
  refine ⟨f,(hD f).1 (hSD hf),((hRead f).1 hf).2,?_⟩
  intro g hg hgf hUg
  have hgD := (hD g).2 hg
  exact hmin g ((hRead g).2 ⟨hgD,hUg⟩) ((hR g f).2 ⟨hgD,hSD hf,hgf⟩)

theorem non_unbounded_ground_graph_constant (M : GroundModelZF C) {K U f : T}
    (hKo : K.val.IsOrdinal) (hU : MeasureOn C K U)
    (hF : GraphFunction f.val K.val K.val) (hBound : ¬ Unbounded K U f) :
    ∃ y : T, y.val ∈ K.val ∧ Large K U (fun i => Edge C f i y) := by
  unfold Unbounded at hBound
  push Not at hBound
  obtain ⟨b,hb,hNot⟩ := hBound
  by_contra! hConst
  obtain ⟨A,hA⟩ := exists_trace M K (aboveAt 0 1 2) (vec2 b f)
  have hA' : IsTrace K A (Above f b) :=
    fun i => (hA i).trans (Iff.rfl.and (realize_aboveAt M 0 1 2 (vec3 i b f)))
  have notAbove := large_not hU hA' hNot
  have noFiber (y : T) (hy : y.val ∈ K.val) : Large K U (fun i => ¬ Edge C f i y) := by
    obtain ⟨B,hB⟩ := exists_trace M K (pairMemAt 2 0 1) (vec2 y f)
    have hB' : IsTrace K B (fun i => Edge C f i y) := by
      intro i
      exact (hB i).trans (Iff.rfl.and (realize_pairMemAt C M 2 0 1 (vec3 i y f)))
    exact large_not hU hB' (hConst y hy)
  have low : Large K U (fun i => ∀ y : T, y.val ∈ b.val → ¬ Edge C f i y) := by
    have hi := large_bounded_all M hU hb (Formula.not (pairMemAt 2 0 1)) (extend f emptyEnv)
      (fun y hy => large_congr (noFiber y (hKo.mem_trans hy hb))
        (fun i _ => not_congr (realize_pairMemAt C M 2 0 1 (vec3 i y f)).symm))
    refine large_congr hi (fun i _ => forall_congr' (fun y => ?_))
    exact imp_congr_right (fun _ => not_congr (realize_pairMemAt C M 2 0 1 (vec3 i y f)))
  refine no_large_empty hU (large_and hU notAbove (large_and hU low (noFiber b hb))) ?_
  rintro i hi ⟨na,small,same⟩
  obtain ⟨y,hy,he⟩ := hF.total i.val hi
  let y' : T := ⟨y,C.transitive hy K.property⟩
  rcases ZFSet.IsOrdinal.mem_trichotomous (hKo.mem hy) (hKo.mem hb) with lt|eq|gt
  · exact small y' lt he
  · exact same ((show y'=b from Subtype.ext eq) ▸ he)
  · exact na ⟨y',he,gt⟩

#print axioms least_unbounded_ground_graph
#print axioms non_unbounded_ground_graph_constant
end KYGroundModel.PriorLeastUnbounded

