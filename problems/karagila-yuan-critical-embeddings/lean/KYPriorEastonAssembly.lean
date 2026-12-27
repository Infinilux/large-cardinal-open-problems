import KYPriorEastonTransport
import KYPriorEastonStages

set_option maxHeartbeats 700000
set_option Elab.async false

namespace KYGroundModel.PriorEastonAssembly
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.PriorEastonStages
open KYGroundModel.PriorEastonConditions (Condition BoundsWithin)
open KYGroundModel.PriorEastonTransport
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYFinalRank (ωSet natSet mem_ωSet)
open scoped Classical
universe u

variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

structure StageData (Ω K A L R : GroundType C) : Prop where
  active : ∀ a : GroundType C, a.val ∈ A.val ↔ a.val ∈ K.val ∧ Inaccessible C Ω a ∧ ¬ Mahlo C Ω a
  cutoff : ∀ δ : GroundType C, δ.val ∈ R.val ↔ (δ.val ∈ K.val ∨ δ=K) ∧
    (Ω=δ ∨ Ω.val ∈ δ.val) ∧ Regular C δ
  successor : ∀ a b : GroundType C, ZFSet.pair a.val b.val ∈ L.val ↔
    a.val ∈ A.val ∧ SuccCard C K a b
  graph : GraphFunction L.val A.val K.val

def stageDataAt {n} (Ω K A L R : Fin n) : Formula n :=
  .and (Axioms.all (Axioms.equiv (.mem 0 A.succ)
    (.and (.mem 0 K.succ) (activeAt Ω.succ 0))))
  (.and (Axioms.all (Axioms.equiv (.mem 0 R.succ)
    (.and (Axioms.disj (.mem 0 K.succ) (.eq 0 K.succ)) (cutoffAt Ω.succ 0))))
  (.and (Axioms.all (Axioms.equiv (.mem 0 L.succ)
    (.ex (.ex ((pairAt 2 1 0).and
      ((Formula.mem 1 A.succ.succ.succ).and (succCardAt K.succ.succ.succ 1 0)))))))
    (CriticalSentenceParts.arrowAt L A K)))

include M in
theorem realize_stageDataAt {n} (Ω K A L R : Fin n) (η : Fin n → GroundType C) :
    realize GroundMem (stageDataAt Ω K A L R) η ↔ StageData C (η Ω) (η K) (η A) (η L) (η R) := by
  simp only [stageDataAt,realize,Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_disj,
    activeAt,cutoffAt,realize_inaccessibleAt (M:=M),realize_mahloAt (M:=M),realize_regularAt (M:=M),
    ground_realize_pairAt C M,realize_succCardAt (M:=M),CriticalSentenceParts.realize_arrowAt C M]
  change (((∀ a : GroundType C, a.val ∈ (η A).val ↔ a.val ∈ (η K).val ∧
        Inaccessible C (η Ω) a ∧ ¬ Mahlo C (η Ω) a)) ∧
      (∀ δ : GroundType C, δ.val ∈ (η R).val ↔ (δ.val ∈ (η K).val ∨ δ=η K) ∧
        (η Ω=δ ∨ (η Ω).val ∈ δ.val) ∧ Regular C δ) ∧
      (∀ p : GroundType C, p.val ∈ (η L).val ↔ ∃ a b : GroundType C, p.val=ZFSet.pair a.val b.val ∧
        a.val ∈ (η A).val ∧ SuccCard C (η K) a b) ∧
      GraphFunction (η L).val (η A).val (η K).val) ↔ _
  constructor
  · rintro ⟨ha,hr,hl,hg⟩
    refine ⟨ha,hr,fun a b => ?_,hg⟩
    constructor
    · intro h
      let p : GroundType C := ⟨_,C.transitive h (η L).property⟩
      obtain ⟨a',b',he,hA,hB⟩ := (hl p).1 h
      obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.1 he
      exact ⟨(Subtype.ext h₁ : a=a').symm ▸ hA,
        (Subtype.ext h₁ : a=a').symm ▸ (Subtype.ext h₂ : b=b').symm ▸ hB⟩
    · rintro ⟨hA,hB⟩
      let p : GroundType C := ⟨_,rawPair_ground C M a.property b.property⟩
      exact (hl p).2 ⟨a,b,rfl,hA,hB⟩
  · intro h
    refine ⟨h.active,h.cutoff,fun p => ?_,h.graph⟩
    constructor
    · intro hp
      obtain ⟨a,ha,b,hb,he⟩ := h.graph.entries p.val hp
      let a' : GroundType C := ⟨a,C.transitive ha (η A).property⟩
      let b' : GroundType C := ⟨b,C.transitive hb (η K).property⟩
      exact ⟨a',b',he,ha,((h.successor a' b').1 (he ▸ hp)).2⟩
    · rintro ⟨a,b,he,ha,hb⟩
      exact he.symm ▸ ((h.successor a b).2 ⟨ha,hb⟩)

include M in
theorem actual_stage_data (Ω K : GroundType C) (hK : Inaccessible C Ω K) :
    ∃ A L R : GroundType C, StageData C Ω K A L R := by
  obtain ⟨A,hA⟩ := actual_active_set C (M:=M) Ω K
  obtain ⟨R,hR⟩ := actual_cutoff_set C (M:=M) Ω K
  obtain ⟨L,hL,hLexact⟩ := actual_successor_table C (M:=M) Ω K A hK
    (fun a ha => ⟨((hA a).1 ha).1,((hA a).1 ha).2.1⟩)
  exact ⟨A,L,R,hA,hR,hLexact,hL⟩

theorem stage_bounds {Ω K A L R : GroundType C} (hK : K.val.IsOrdinal) (hS : StageData C Ω K A L R) :
    BoundsWithin C A L K := by
  intro a b _ hp z hz
  exact hK.isTransitive.mem_trans hz (((hS.successor a b).1 hp).2.1)

def zero (C : CodedGround P) (M : GroundModelZF C) : GroundType C := ⟨∅,empty_ground C M⟩
def one (C : CodedGround P) (M : GroundModelZF C) : GroundType C :=
  ⟨{(∅ : ZFSet.{u})},singleton_ground C M (empty_ground C M)⟩
def bits (C : CodedGround P) (M : GroundModelZF C) : GroundType C :=
  ⟨{(∅ : ZFSet.{u}), {(∅ : ZFSet.{u})}},
    pair_ground C M (empty_ground C M) (one C M).property⟩

theorem empty_condition {Ω K A L R : GroundType C} (hΩ : Ω.val = ωSet) (hS : StageData C Ω K A L R) :
    Condition C (zero C M) A Ω L (bits C M) R := by
  have zω : (∅ : ZFSet.{u}) ∈ Ω.val := by
    rw [hΩ]
    exact (mem_ωSet _).2 ⟨0,natSet_zero.symm⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    exact (ZFSet.notMem_empty _ hz).elim
  · intro a n i d b b' hb _
    exact (ZFSet.notMem_empty _ hb).elim
  · intro δ hδ
    obtain ⟨_,hc,hd⟩ := (hS.cutoff δ).1 hδ
    have h0 : (∅ : ZFSet.{u}) ∈ δ.val := hc.elim
      (fun h => h ▸ zω) (fun h => hd.1.1.isTransitive.mem_trans zω h)
    refine ⟨zero C M,h0,fun a _ _ h => ?_⟩
    obtain ⟨tail,hm⟩ := h
    exact (ZFSet.notMem_empty _ hm).elim
  · intro a ha
    obtain ⟨b,hb,hp⟩ := hS.graph.total a.val ha
    let α : GroundType C := ⟨b,C.transitive hb K.property⟩
    have hα := ((hS.successor a α).1 hp).2
    have hai := ((hS.active a).1 ha).2.1
    have h0 := hα.2.1.1.isTransitive.mem_trans
      (hai.2.1.1.1.isTransitive.mem_trans zω hai.1) hα.2.2.1
    refine ⟨α,zero C M,zero C M,zero C M,h0,hp,?_,⟨?_,?_,?_⟩,?_⟩
    · intro z
      exact ⟨fun h => (ZFSet.notMem_empty _ h).elim,
        fun h => (ZFSet.notMem_empty _ h.1).elim⟩
    · intro x hx
      exact (ZFSet.notMem_empty _ hx).elim
    · intro p hp'
      exact (ZFSet.notMem_empty _ hp').elim
    · intro x y z hy _
      exact (ZFSet.notMem_empty _ hy).elim
    · intro x hx
      exact (ZFSet.notMem_empty _ hx).elim

theorem empty_rows (A Ω L : GroundType C) :
    PriorEastonRows.Rows C (zero C M) A Ω L (zero C M) := by
  have h (a n i j : GroundType C) : PriorEastonRows.RowValue C (zero C M) (zero C M) a n i j ↔ i=j := by
    exact ⟨fun h => h.elim (fun z => (ZFSet.notMem_empty _ z).elim) And.left,
      fun he => .inr ⟨he,fun ⟨_,hm⟩ => ZFSet.notMem_empty _ hm⟩⟩
  refine ⟨fun z hz => (ZFSet.notMem_empty _ hz).elim, fun a _ n _ α _ => ⟨?_,?_,?_,?_⟩⟩
  · intro i hi
    exact ⟨i,hi,(h a n i i).2 rfl⟩
  · intro i hi
    exact ⟨i,hi,(h a n i i).2 rfl⟩
  · intro i _ j _ d _ he
    exact ((h a n i j).1 he.1).symm.trans ((h a n i d).1 he.2)
  · intro j _ i _ d _ he
    exact ((h a n i j).1 he.1).trans ((h a n d j).1 he.2).symm

variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)
local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

theorem stage_data_transfer (A L R : GroundType C) (_h : StageData C Ω K A L R) :
    StageData V₁ (J Ω) (J K) (J A) (J L) (J R) := by
  have hsrc := (realize_stageDataAt C (M:=M) 0 1 2 3 4 ![Ω,K,A,L,R]).2 _h
  have ht := (j_elementary M AC hΩ hΩK hU (stageDataAt 0 1 2 3 4) ![Ω,K,A,L,R]).2 hsrc
  exact (realize_stageDataAt V₁ (M:=Z₁) 0 1 2 3 4 (fun i => J (![Ω,K,A,L,R] i))).1 ht

/-- All ground stage/condition/row code parameters are actual model sets,
and their transported stage definitions hold in the actual collapsed ground.
The empty code belongs to both source pools. -/
theorem native_paired_pools (_hK : Inaccessible C Ω K) :
    ∃ A L R Q G : GroundType C, ∃ Q' G' : GroundType V₁,
      StageData C Ω K A L R ∧ StageData V₁ (J Ω) (J K) (J A) (J L) (J R) ∧
      (∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A Ω L (bits C M) R) ∧
      (∀ g : GroundType C, g.val ∈ G.val ↔ g.val ∈ Q.val ∧ PriorEastonRows.Rows C g A Ω L (zero C M)) ∧
      (∀ p : GroundType V₁, p.val ∈ Q'.val ↔
        Condition V₁ p (J A) (J Ω) (J L) (J (bits C M)) (J R)) ∧
      (∀ g : GroundType V₁, g.val ∈ G'.val ↔
        g.val ∈ Q'.val ∧ PriorEastonRows.Rows V₁ g (J A) (J Ω) (J L) (J (zero C M))) ∧
      J Q = Q' ∧ J G = G' ∧ (∅ : ZFSet.{u}) ∈ Q.val ∧ (∅ : ZFSet.{u}) ∈ G.val := by
  obtain ⟨A,L,R,hS⟩ := actual_stage_data C (M:=M) Ω K _hK
  obtain ⟨Q,G,Q',G',hQ,hG,hQ',hG',hQt,hGt⟩ :=
    paired_exact_pools M AC hΩ hΩK hU A Ω L (bits C M) R (zero C M)
      (stage_bounds C _hK.2.1.1.1 hS)
  have h0Q := (hQ (zero C M)).2 (empty_condition C M hΩ hS)
  refine ⟨A,L,R,Q,G,Q',G',hS,stage_data_transfer C M AC hΩ hΩK hU A L R hS,
    hQ,hG,hQ',hG',hQt,hGt,h0Q,?_⟩
  exact (hG (zero C M)).2 ⟨h0Q,empty_rows C M A Ω L⟩

#print axioms native_paired_pools
end KYGroundModel.PriorEastonAssembly
