import KYPortableTailKClosure
import KYPortableTailDenseGCH

/-! Shrink the true high-tail closure task to the actual lower-bound
lemma in the target. With normal seed and lower fixation, every old
κ-small set of target members belongs to the target. Hence every old
ordinal below the source κ⁺, and every old descending history of that
length consisting of target conditions, also belongs to the target. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalSeed (Edge FunctionCode)
open PortableCandidate (Certificate diagonalMap range_transitive)
open KYGroundModel.PortableMeasure (NamedChoice)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1650000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
local notation "Tgt" => ChartTarget (K:=K) (U:=U) R
local notation "S" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
variable (C : Certificate R M K U)
local notation "N" => (chartTarget_ZF R M C)
local notation "j" => (diagonalMap R M C)
local notation "Range" => (FiniteRowTransfer.Range R K U)

private def rangeMemberF : Formula 2 :=
  .ex (pairMemAt 2 0 1)

include M C in
theorem chart_contains_empty (d : A) (hd : ∀ y, ¬ R y d) : Range d := by
  let z := InternalOmega.zero S N
  let inc := chartTarget_inclusion R M (K:=K) (U:=U)
  have h : inc.map z=d := by
    apply ext R M
    intro y
    refine ⟨?_,fun h => (hd y h).elim⟩
    intro hy
    obtain ⟨y',hy',_⟩ := inc.lift_member z y hy
    exact (InternalOmega.not_mem_zero S N y' hy').elim
  exact h ▸ z.property

include M C in
theorem chart_contains_old_output_range {I d F : A}
    (hd : ∀ y, R y d → Range y) (hi : ∀ i, R i I → Range i)
    (hF : ModelCodedSurjection R M I d F) (hOwn : Range F) : Range d := by
  let f : Tgt := ⟨F,hOwn⟩
  let inc := chartTarget_inclusion R M (K:=K) (U:=U)
  let ψ : Def S (fun y => ∃ i, Edge S N f i y) :=
    ⟨1,rangeMemberF,![f],fun y => by
      simp only [rangeMemberF,realize,realize_pairMemAt_any S N,Edge]; rfl⟩
  let D := sUnion S N (sUnion S N f)
  let v := sep S N D ψ
  have read (y : Tgt) : S y v ↔ ∃ i, Edge S N f i y := by
    exact (mem_sep S N D ψ y).trans ⟨And.right,fun h => by
      obtain ⟨i,he⟩ := h
      exact ⟨second_mem_doubleUnion S N he,i,he⟩⟩
  have eq : inc.map v=d := by
    apply ext R M
    intro y
    constructor
    · intro hy
      obtain ⟨y',hy',hyy⟩ := inc.lift_member v y hy
      obtain ⟨i,he⟩ := (read y').1 hy'
      have hE : Edge R M F i.val y'.val := (inc.edge_iff S R N M f i y').2 he
      obtain ⟨i₀,y₀,_,hy₀,e⟩ := hF.entries _ hE
      obtain ⟨_,ey⟩ := pair_inj R M e
      have hR : R (inc.map y') d := by
        change R y'.val d
        exact ey.symm ▸ hy₀
      exact hyy ▸ hR
    · intro hy
      obtain ⟨i,hiI,he⟩ := hF.onto y hy
      let y' : Tgt := ⟨y,hd y hy⟩
      let i' : Tgt := ⟨i,hi i hiI⟩
      exact (inc.mem_iff y' v).2 ((read y').2 ⟨i',(inc.edge_iff S R N M f i' y').1 he⟩)
  exact eq ▸ v.property

theorem chart_contains_old_small_set {I d F : A}
    (AC : NamedChoice R M) (seed : ChartIdentitySeed R M (K:=K) (U:=U) I)
    (hFix : ∀ x, R x K → (j x).val=x)
    (hF : CodedInjection R M d K F) (hd : ∀ y, R y d → Range y) : Range d := by
  by_cases hh : ∃ y, R y d
  · obtain ⟨y,hy⟩ := hh
    obtain ⟨J,hJ⟩ := coded_identity_bij R M K
    obtain ⟨L,hL⟩ := coded_surjection_from_injection R M hF hJ hy
    have hOld : Range L := chart_closed_under_old_K_sequences R M C AC seed hFix
      hL.toFunctionCode (fun i w _ he => by
        obtain ⟨i',w',_,hw',hEq⟩ := hL.entries _ he
        obtain ⟨_,ew⟩ := pair_inj R M hEq
        exact ew.symm ▸ hd _ hw')
    exact chart_contains_old_output_range R M C hd
      (fun i hi => range_transitive R M K U hi (literalK R M seed).property) hL hOld
  · exact chart_contains_empty R M C d (fun y hy => hh ⟨y,hy⟩)

theorem chart_contains_every_ordinal_below_source_κsucc {I Θ b : A}
    (AC : NamedChoice R M) (seed : ChartIdentitySeed R M (K:=K) (U:=U) I)
    (hFix : ∀ x, R x K → (j x).val=x)
    (hΘ : CodedSuccessorCard R M b K Θ) :
    ∀ d, R d Θ → Range d := by
  let ψ : Def R (fun d => ¬ Range d) :=
    ⟨2,.not (GlobalUltrapowerSentence.rangeAt 1 2 0),![K,U],fun d => by
      exact not_congr (FiniteRowTransfer.realize_range R 1 2 0 (extend d ![K,U]))⟩
  let bad := sep R M Θ ψ
  have read (d : A) : R d bad ↔ R d Θ ∧ ¬ Range d := mem_sep R M Θ ψ d
  intro d hd
  by_contra hn
  obtain ⟨a,ha,hm⟩ := (Axioms.realize_axFoundation R).1 (M _ .foundation)
    bad ⟨d,(read d).2 ⟨hd,hn⟩⟩
  obtain ⟨haΘ,han⟩ := (read a).1 ha
  obtain ⟨J,hJ⟩ := smallness_below_coded_successor R M hΘ haΘ
  apply han (chart_contains_old_small_set R M C AC seed hFix hJ ?_)
  intro x hx
  by_contra hn'
  exact hm x hx ((read x).2 ⟨hΘ.2.1.1.1 x a hx haΘ,hn'⟩)

#print axioms chart_contains_old_small_set
#print axioms chart_contains_every_ordinal_below_source_κsucc

theorem old_function_graph_injects_into_index_bound {d b Q F I : A}
    (hF : FunctionCode R M F d b) (hI : CodedInjection R M d Q I) :
    ∃ J, CodedInjection R M F Q J := by
  let P p k := ∃ i y, p=pair R M i y ∧ ordEdge R M I i k
  have hP : Def R (fun p => ∃ z k, p=pair R M z k ∧ P z k) := by
    refine ⟨1,by exact (show Formula 2 from
      .ex (.ex ((pairAt 2 1 0).and (.ex (.ex
        ((pairAt 3 1 0).and (pairMemAt 5 1 2))))))),![I],?_⟩
    intro p
    simp only [P,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,ordEdge]
    rfl
  obtain ⟨J,hJ,hEnt⟩ := owned_graph_trace R M F Q P hP
  refine ⟨J,CodedInjection.of_trace R M hJ hEnt ?_ ?_ ?_⟩
  · intro p hp
    obtain ⟨i,y,hi,_,e⟩ := hF.entries p hp
    obtain ⟨k,hk,ek⟩ := hI.total i hi
    exact ⟨k,hk,i,y,e,ek⟩
  · rintro p k l _ _ _ ⟨i,y,e,ek⟩ ⟨i',y',e',el⟩
    obtain ⟨ei,_⟩ := pair_inj R M (e.symm.trans e')
    exact hI.single _ _ _ ek (ei.symm ▸ el)
  · rintro p p' k hp hp' _ ⟨i,y,e,ei⟩ ⟨i',y',e',ei'⟩
    have eii := hI.one _ _ _ ei ei'
    subst i'
    have ey : Edge R M F i y := by
      change R (pair R M i y) F
      rw [← e]
      exact hp
    have ey' : Edge R M F i y' := by
      change R (pair R M i y') F
      rw [← e']
      exact hp'
    exact e.trans ((hF.single _ _ _ ey ey') ▸ e'.symm)

/-- Actual old history ownership for every proper prefix below the old
κ⁺, without assuming the target κ⁺ already identified. -/
theorem chart_contains_old_short_history {I Θ B d F T : A}
    (AC : NamedChoice R M) (seed : ChartIdentitySeed R M (K:=K) (U:=U) I)
    (hFix : ∀ x, R x K → (j x).val=x)
    (hΘ : CodedSuccessorCard R M B K Θ) (hd : R d Θ)
    (hF : FunctionCode R M F d T)
    (hm : ∀ i y, R i d → Edge R M F i y → Range y) : Range F := by
  obtain ⟨J,hJ⟩ := smallness_below_coded_successor R M hΘ hd
  obtain ⟨J',hJ'⟩ := old_function_graph_injects_into_index_bound R M hF hJ
  have hOrd : CodedOrdinal R Θ := hΘ.2.1.1
  have hIdx (i : A) (hi : R i d) : Range i :=
    chart_contains_every_ordinal_below_source_κsucc R M C AC seed hFix hΘ i (hOrd.1 i d hi hd)
  apply chart_contains_old_small_set R M C AC seed hFix hJ'
  intro p hp
  obtain ⟨i,y,hi,_,e⟩ := hF.entries p hp
  have hEd : Edge R M F i y := by
    change R (pair R M i y) F
    rw [← e]
    exact hp
  let i' : Tgt := ⟨i,hIdx i hi⟩
  let y' : Tgt := ⟨y,hm i y hi hEd⟩
  let inc := chartTarget_inclusion R M (K:=K) (U:=U)
  have hPair := inc.pair_map S R N M i' y'
  have hRange : Range (pair R M i y) := hPair ▸ (pair S N i' y').property
  exact e.symm ▸ hRange

#print axioms old_function_graph_injects_into_index_bound
#print axioms chart_contains_old_short_history

end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
