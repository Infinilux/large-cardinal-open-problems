import KYSyntacticLiteralEastonConditions
import KYSyntacticCollapseDecisionRecursion
import KYPortableGroundUltraChoice
import KYPortableMeasuredRegular

/-! Literal union of an old descending Easton history. The index
sequence is an actual model-owned graph, not an external family. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS InternalZF
open InternalSeed (FunctionCode)
open KYGroundModel.UltrapowerSentence (boundedAll)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1200000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "edge₀" => InternalSeed.Edge R M
local notation "entry" => PortableCohen.tuple R M

def HistoryUnion (F p : A) : Prop :=
  ∀ z, R z p ↔ ∃ i q, edge₀ F i q ∧ R z q

private def rangeMemberF : Formula 2 := .ex (pairMemAt 2 0 1)

theorem exists_history_union (F : A) : ∃ p, HistoryUnion R M F p := by
  let ψ : Def R (fun q => ∃ i, edge₀ F i q) :=
    ⟨1,rangeMemberF,![F],fun q => by
      simp only [rangeMemberF,realize,realize_pairMemAt_any R M,InternalSeed.Edge]
      rfl⟩
  let D := sUnion R M (sUnion R M F)
  let T := sep R M D ψ
  have read (q : A) : R q T ↔ ∃ i, edge₀ F i q := by
    exact (mem_sep R M D ψ q).trans ⟨And.right,fun h => by
      obtain ⟨i,he⟩ := h
      exact ⟨PortableGroundUltrapower.second_mem_doubleUnion R M he,i,he⟩⟩
  refine ⟨sUnion R M T,?_⟩
  intro z
  rw [mem_sUnion R M]
  exact ⟨fun ⟨q,hq,hz⟩ => by
      obtain ⟨i,he⟩ := (read q).1 hq
      exact ⟨i,q,he,hz⟩,
    fun ⟨i,q,he,hz⟩ => ⟨q,(read q).2 ⟨i,he⟩,hz⟩⟩

theorem history_edge_typed {a Q F i q : A} (hF : FunctionCode R M F a Q)
    (e : edge₀ F i q) : R i a ∧ R q Q := by
  obtain ⟨i',q',hi,hq,ep⟩ := hF.entries _ e
  obtain ⟨rfl,rfl⟩ := pair_inj R M ep
  exact ⟨hi,hq⟩

theorem history_union_valid {Q a F p D Ω C Bit Cuts : A}
    (pool : Pool R M Q D Ω C Bit Cuts) (hF : FunctionCode R M F a Q)
    (hP : HistoryUnion R M F p) : Valid R M p D Ω C Bit := by
  intro z hz
  obtain ⟨i,q,he,hzq⟩ := (hP z).1 hz
  exact ((pool q).1 (history_edge_typed R M hF he).2).valid z hzq

theorem history_union_partial {Q a F p D Ω C Bit Cuts : A}
    (pool : Pool R M Q D Ω C Bit Cuts) (ha : CodedOrdinal R a)
    (hF : FunctionCode R M F a Q) (hDesc : CodedDescending R M Q a F)
    (hP : HistoryUnion R M F p) : Partial R M p := by
  intro α n x d b b' hb hb'
  obtain ⟨i,q,e,hq⟩ := (hP _).1 hb
  obtain ⟨j,s,e',hs⟩ := (hP _).1 hb'
  obtain ⟨hi,hqQ⟩ := history_edge_typed R M hF e
  obtain ⟨hj,hsQ⟩ := history_edge_typed R M hF e'
  rcases ha.2 i j hi hj with same | lower | upper
  · subst j
    have eq := hF.single _ _ _ e e'
    exact ((pool q).1 hqQ).single _ _ _ _ _ _ hq (eq.symm ▸ hs)
  · exact ((pool s).1 hsQ).single _ _ _ _ _ _
      (hDesc i j q s hi hj lower hqQ hsQ e e' _ hq) hs
  · exact ((pool q).1 hqQ).single _ _ _ _ _ _ hq
      (hDesc j i s q hj hi upper hsQ hqQ e' e _ hs)

theorem history_union_active {F p c : A} (hP : HistoryUnion R M F p) :
    Active R M p c ↔ ∃ i q, edge₀ F i q ∧ Active R M q c := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨i,q,hq,he⟩ := (hP _).1 ht
    exact ⟨i,q,hq,t,he⟩
  · rintro ⟨i,q,hq,t,ht⟩
    exact ⟨t,(hP _).2 ⟨i,q,hq,ht⟩⟩

theorem history_union_below {F p Q : A} (hP : HistoryUnion R M F p) :
    BelowHistory R M Q F p :=
  fun q _ ⟨i,e⟩ z hz => (hP z).2 ⟨i,q,e,hz⟩

#print axioms exists_history_union
#print axioms history_union_partial

/-- Model Choice selects one actual coded functional subgraph of a
pure definable, set-bounded total family. -/
theorem choose_history_rows (AC : KYGroundModel.PortableMeasure.NamedChoice R M)
    (a B : A) (P : A → A → Prop)
    (hP : Def R (fun z => ∃ x y, z=pair R M x y ∧ P x y))
    (hTot : ∀ i, R i a → ∃ y, R y B ∧ P i y) :
    ∃ F, FunctionCode R M F a B ∧ ∀ i y, edge₀ F i y → P i y := by
  obtain ⟨L,hL,hLE⟩ := owned_graph_trace R M a B P hP
  let X (i : PortableGroundUltrapower.Index R a) (y : A) := R y B ∧ P i.val y
  have files : PortableGroundUltrapower.GraphCode R M a X L := by
    intro p
    constructor
    · intro hp
      obtain ⟨i,y,hi,hy,e⟩ := hLE _ hp
      have he : edge₀ L i y := by
        change R (pair R M i y) L
        rw [← e]
        exact hp
      exact ⟨⟨i,hi⟩,y,e,hy,((hL _ _).1 he).2.2⟩
    · rintro ⟨i,y,rfl,hy,h⟩
      exact (hL _ _).2 ⟨i.property,hy,h⟩
  obtain ⟨W,F,hF,hS⟩ := PortableGroundUltrapower.choiceGraph R M a AC files
    (fun i => hTot i.val i.property)
  have read (i : PortableGroundUltrapower.Index R a) (y : A) :=
    PortableGroundUltrapower.graphCode_edges R M a hF i y
  have sound (i : PortableGroundUltrapower.Index R a) (y : A)
      (h : PortableGroundUltrapower.LeastRow R M L W i.val y) := (hL _ _).1 h.1
  refine ⟨F,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨y,hy,_⟩ := hS ⟨i,hi⟩
    exact ⟨y,(sound ⟨i,hi⟩ y hy).2.1,(read ⟨i,hi⟩ y).2 hy⟩
  · intro p hp
    obtain ⟨i,y,e,hy⟩ := (hF p).1 hp
    exact ⟨i.val,y,i.property,(sound i y hy).2.1,e⟩
  · intro i y z ey ez
    obtain ⟨j,w,e,hw⟩ := (hF _).1 ey
    obtain ⟨eLeft,_⟩ := pair_inj R M e
    let i' : PortableGroundUltrapower.Index R a := ⟨i,eLeft.symm ▸ j.property⟩
    obtain ⟨_,_,unique⟩ := hS i'
    exact (unique y ((read i' y).1 ey)).trans (unique z ((read i' z).1 ez)).symm
  · intro i y hy
    obtain ⟨j,w,e,hw⟩ := (hF _).1 hy
    obtain ⟨eLeft,eRight⟩ := pair_inj R M e
    exact eLeft.symm ▸ eRight.symm ▸ (sound j w hw).2.2

def SupportBelow (p D δ b : A) : Prop :=
  ∀ a, R a D → R a δ → Active R M p a → R a b ∨ a=b

private def supportBelowAt {n} (p D δ b : Fin n) : Formula n :=
  boundedAll D (Axioms.imp
    ((Formula.mem 0 δ.succ).and (PriorEastonConditions.activeAt p.succ 0))
    (Axioms.disj (.mem 0 b.succ) (.eq 0 b.succ)))

private theorem realize_supportBelowAt {n} (p D δ b : Fin n) (ρ : Fin n → A) :
    realize R (supportBelowAt p D δ b) ρ ↔ SupportBelow R M (ρ p) (ρ D) (ρ δ) (ρ b) := by
  simp only [supportBelowAt,SupportBelow,Active,PriorEastonConditions.activeAt,
    realize_model_boundedAll R,realize,realize_pairMemAt_any R M,Axioms.realize_imp,
    Axioms.realize_disj,and_imp]
  rfl

private def belowForHistoryAt {n} (F D δ i b : Fin n) : Formula n :=
  .ex ((pairMemAt F.succ i.succ 0).and (supportBelowAt 0 D.succ δ.succ b.succ))

private theorem realize_belowForHistoryAt {n} (F D δ i b : Fin n) (ρ : Fin n → A) :
    realize R (belowForHistoryAt F D δ i b) ρ ↔ ∃ p,
      edge₀ (ρ F) (ρ i) p ∧ SupportBelow R M p (ρ D) (ρ δ) (ρ b) := by
  simp only [belowForHistoryAt,realize,realize_pairMemAt_any R M,InternalSeed.Edge,realize_supportBelowAt R M]
  rfl

/-- At a cut whose true regularity is available, choose an actual graph
of one bound per condition; it cannot be cofinal at a shorter length. -/
theorem history_union_bounded_at_regular_cut
    (AC : KYGroundModel.PortableMeasure.NamedChoice R M)
    {Q a F p D Ω C Bit Cuts δ : A} (pool : Pool R M Q D Ω C Bit Cuts)
    (hF : FunctionCode R M F a Q) (hP : HistoryUnion R M F p)
    (hCut : R δ Cuts) (haδ : R a δ)
    (hδ : realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => δ)) :
    ∃ β, R β δ ∧ SupportBelow R M p D δ β := by
  have hReg := hδ
  simp only [PriorEastonStages.regularAt,realize,realize_model_boundedAll R,
    realize_cardAt_internal R M,InternalSeed.realize_arrowAt_any R M,
    realize_cofinal_graph R M] at hReg
  let P i b := ∃ q, edge₀ F i q ∧ SupportBelow R M q D δ b
  let φ : Formula 4 := .ex (.ex ((pairAt 2 1 0).and (belowForHistoryAt 3 4 5 1 0)))
  have hφ : Def R (fun z => ∃ i b, z=pair R M i b ∧ P i b) := by
    refine ⟨3,φ,![F,D,δ],fun z => ?_⟩
    simp only [φ,realize,P,realize_pairAt_any R M,realize_belowForHistoryAt R M]
    rfl
  obtain ⟨T,hT,hRead⟩ := choose_history_rows R M AC a δ P hφ (by
    intro i hi
    obtain ⟨q,hq,he⟩ := hF.total i hi
    obtain ⟨b,hb,hh⟩ := ((pool q).1 hq).support δ hCut
    exact ⟨b,hb,q,he,hh⟩)
  have hN : ¬ ∀ z, R z δ → ∃ j b, R j a ∧ R b δ ∧ edge₀ T j b ∧ (R z b ∨ z=b) :=
    fun h => hReg.2 a haδ ⟨T,hT,h⟩
  push Not at hN
  obtain ⟨β,hβ,hb⟩ := hN
  refine ⟨β,hβ,fun c hc hcδ hA => ?_⟩
  obtain ⟨i,q,he,hq⟩ := (history_union_active R M hP).1 hA
  have hi := (history_edge_typed R M hF he).1
  obtain ⟨b,hbδ,hei⟩ := hT.total i hi
  obtain ⟨q',he',hbound⟩ := hRead i b hei
  have hEq := hF.single _ _ _ he he'
  have hCb := hbound c hc hcδ (hEq ▸ hq)
  have hNot := hb i b hi hbδ hei
  have hbβ : R b β := (hReg.1.1.2 β b hβ hbδ).resolve_left hNot.2 |>.resolve_left hNot.1
  rcases hCb with h|rfl
  · exact .inl ((CodedOrdinal.member R M hReg.1.1 hβ).1 c b h hbβ)
  · exact .inl hbβ

#print axioms choose_history_rows
#print axioms history_union_bounded_at_regular_cut

end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
