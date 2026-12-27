import KYPriorGlobalRank
import KYPriorGlobalSemantic

set_option maxHeartbeats 950000
set_option Elab.async false

/-! Source-local literal bounded support provides the actual tail
equality required at the moved ordinal in §5. -/
namespace KYGroundModel.PriorSelectorTail

open KYForcingNames GroundDischarge GroundHS GroundOrbit
open PriorEastonConditions PriorEastonForcingCodes PriorEastonAtomicRows
open PriorEastonFamilyAdmission PriorEastonRowAction PriorEastonFamilyHS
open PriorEastonOpposingBits (stage_local_facts)
open PriorEastonAssembly (zero one bits StageData)
open PriorEastonStages
open PriorGlobalNames PriorGlobalRank PriorGlobalSupport
open CriticalSentenceParts (GraphFunction)
open UniformSupportChoice.ActualNameBridge (kpairName val_kpairName smul_kpairName)
open scoped Classical
noncomputable section
universe u v
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C
variable {Q : GroundType C}
local notation "ℙ" => Typed Q.val
variable {A Ω K L R : GroundType C}
variable {G : Type v} [Group G] [MulAction G (Typed Q.val)]

theorem translated_value (selector : Bool) (hL : GraphFunction L.val A.val K.val)
    (g : G) (top : ℙ) (hTop : g • top=top) (Ω n i : T) {F : Set ℙ}
    (htop : top∈F) (x : ZFSet.{u}) :
    x∈Name.val F (g • indexedName C M selector hL top Ω n i) ↔
      ∃ (a : T) (ha : a.val∈A.val),
        x=ZFSet.pair a.val (Name.val F (g • childName C M selector top a n i (boundAt C hL a ha) Ω)) := by
  rw [Name.mem_val_iff]
  simp only [Name.entries_smul]
  constructor
  · rintro ⟨p,hp,y,⟨⟨q,z⟩,hz,he⟩,hy⟩
    obtain ⟨rfl,a,ha,rfl⟩ := (indexedName_entries C M selector hL top Ω n i q z).mp hz
    have hid := congrArg Prod.snd he
    change g • kpairName q (Name.check q a.val) (childName C M selector q a n i (boundAt C hL a ha) Ω)=y at hid
    refine ⟨a,ha,hy.symm.trans ?_⟩
    rw [←hid,smul_kpairName g _ hTop,Name.smul_check g _ hTop,val_kpairName htop,Name.val_check htop]
  · rintro ⟨a,ha,rfl⟩
    let z := childName C M selector top a n i (boundAt C hL a ha) Ω
    let y := kpairName top (Name.check top a.val) (g • z)
    refine ⟨top,htop,y,⟨(top,kpairName top (Name.check top a.val) z),?_ ,?_⟩,?_⟩
    · exact (indexedName_entries C M selector hL top Ω n i _ _).mpr ⟨rfl,a,ha,rfl⟩
    · refine Prod.ext hTop ?_
      change g • kpairName top (Name.check top a.val) z=y
      rw [smul_kpairName g top hTop,Name.smul_check g top hTop]
    · exact (val_kpairName htop _ _).trans (congrArg (fun k => ZFSet.pair k (Name.val F (g • z)))
        (Name.val_check htop _))

theorem translated_functional (selector : Bool) (hL : GraphFunction L.val A.val K.val)
    (g : G) (top : ℙ) (hTop : g • top=top) (Ω n i : T) {F : Set ℙ} (htop : top∈F) :
    KYFinalRank.Functional (Name.val F (g • indexedName C M selector hL top Ω n i)) := by
  intro a x y hx hy
  obtain ⟨b,hb,h₁⟩ := (translated_value C M selector hL g top hTop Ω n i htop _).mp hx
  obtain ⟨c,hc,h₂⟩ := (translated_value C M selector hL g top hTop Ω n i htop _).mp hy
  obtain ⟨hab,hx'⟩ := ZFSet.pair_injective h₁
  obtain ⟨hac,hy'⟩ := ZFSet.pair_injective h₂
  have eq : b=c := Subtype.ext (hab.symm.trans hac)
  subst c
  exact hx'.trans hy'.symm

theorem translated_selector_rank_le
    (hΩ : Ω.val=KYFinalRank.ωSet) (hK : Inaccessible C Ω K)
    (stages : StageData C Ω K A L R)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A Ω L (bits C M) R)
    (S : LiteralAction C M G (Q:=Q) A Ω L R)
    (g : G) (top : ℙ) (hTop : g • top=top) (n : T) (hn : n.val∈Ω.val)
    {F : Set ℙ} (htop : top∈F) :
    (Name.val F (g • selectorName C M stages.graph top Ω n)).rank≤K.val.rank := by
  have hs := internal_limit_rank C M hΩ hK
  apply ZFSet.rank_le_iff.mpr
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (translated_value C M true stages.graph g top hTop Ω n (zero C M) htop _).mp hx
  let α := boundAt C stages.graph a ha
  have hLα := boundAt_edge C stages.graph a ha
  have haRank := ZFSet.rank_lt_of_mem ((stages.active a).mp ha).1
  have hαRank : α.val.rank<K.val.rank := ZFSet.rank_lt_of_mem ((stages.successor a α).mp hLα).2.1
  have hz : (zero C M).val∈α.val := (stage_local_facts C M hΩ stages).1 a α hLα
  obtain ⟨j,hj,hrow⟩ := ((S.rows g).permutation a ha n hn α hLα).total (zero C M) hz
  have hmove := smul_literal_rowName C M S stages.graph pool g top hTop ha hn hLα hz hj hrow
  have hc : (Name.val F (g • childName C M true top a n (zero C M) α Ω)).rank<K.val.rank := by
    change (Name.val F (g • rowName C M top a n (zero C M) α)).rank<K.val.rank
    rw [hmove]
    exact (row_value_rank_le C M top a n j α htop).trans_lt hαRank
  exact (kuratowski_rank_le a.val _ _ (le_max_left _ _) (le_max_right _ _)).trans_lt
    (hs _ (hs _ (max_lt haRank hc)))

theorem selector_tail_agrees
    (hΩ : Ω.val=KYFinalRank.ωSet) (hK : Inaccessible C Ω K)
    (stages : StageData C Ω K A L R)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A Ω L (bits C M) R)
    (S : LiteralAction C M G (Q:=Q) A Ω L R)
    (g : G) (top : ℙ) (hTop : g • top=top) (n : T) (hn : n.val∈Ω.val)
    {F : Set ℙ} (htop : top∈F) :
    ∃ β : T, β.val∈K.val ∧ KYFinalRank.AgreeTail
      (Name.val F (selectorName C M stages.graph top Ω n))
      (Name.val F (g • selectorName C M stages.graph top Ω n)) A.val β.val := by
  have hKR : K.val∈R.val := (stages.cutoff K).mpr ⟨.inr rfl,.inr hK.1,hK.2.1⟩
  obtain ⟨b,hb,hBound⟩ := (S.legal g).support K hKR
  let β : T := ⟨insert b.val b.val,insert_ground C M b.property b.property⟩
  have hs := PriorOrdinalShift.internal_cardinal_succ_closed C (M:=M) Ω K hΩ hK.1 hK.2.1.1 b hb
  refine ⟨β,hs,?_⟩
  intro a ha hba
  let a' : T := ⟨a,C.transitive ha A.property⟩
  have hA := (stages.active a').mp ha
  have hao := hA.2.1.2.1.1.1
  have hba' : b.val∈a := by
    have hbβ : b.val∈β.val := ZFSet.mem_insert_iff.mpr (.inl rfl)
    exact hba.elim (fun h => hao.mem_trans hbβ h) (fun h => h ▸ hbβ)
  let α := boundAt C stages.graph a' ha
  have hLα := boundAt_edge C stages.graph a' ha
  have hz : (zero C M).val∈α.val := (stage_local_facts C M hΩ stages).1 a' α hLα
  have hrow : PriorEastonRows.RowValue C (S.codeOf g) (zero C M) a' n (zero C M) (zero C M) := by
    refine .inr ⟨rfl,?_⟩
    rintro ⟨d,hd⟩
    let tail : T := ⟨_,rawPair_ground C M n.property
      (rawPair_ground C M (zero C M).property (rawPair_ground C M d.property (zero C M).property))⟩
    have he := hBound a' ha hA.1 ⟨tail,hd⟩
    rcases he with h|h
    · exact ZFSet.mem_asymm h hba'
    · exact ZFSet.mem_wf.irrefl.irrefl _ (h ▸ hba')
  let y := Name.val F (rowName C M top a' n (zero C M) α)
  refine ⟨y,(selector_pair_iff C M stages.graph top Ω n htop a' y).mpr ⟨ha,rfl⟩,
    (translated_value C M true stages.graph g top hTop Ω n (zero C M) htop _).mpr ⟨a',ha,?_⟩⟩
  change ZFSet.pair a y=ZFSet.pair a
    (Name.val F (g • rowName C M top a' n (zero C M) α))
  rw [smul_literal_rowName C M S stages.graph pool g top hTop ha hn hLα hz hz hrow]

/-- Every translated selector still chooses an actual row in
the same block; the chosen row index is permuted locally, not
chosen externally in W. -/
theorem translated_actual_selects
    (hΩ : Ω.val=KYFinalRank.ωSet) (stages : StageData C Ω K A L R)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A Ω L (bits C M) R)
    (S : LiteralAction C M G (Q:=Q) A Ω L R)
    (g : G) (top : ℙ) (hTop : g • top=top) (n : T) (hn : n.val∈Ω.val)
    {F : Set ℙ} (htop : top∈F) :
    KYFinalRank.SelectsAtEveryCoord A.val
      (Name.val F (globalFamilyName C M stages.graph top Ω))
      (Name.val F (g • selectorName C M stages.graph top Ω n)) n.val := by
  intro a ha
  let a' : T := ⟨a,C.transitive ha A.property⟩
  let α := boundAt C stages.graph a' ha
  have hα := boundAt_edge C stages.graph a' ha
  have hz := (stage_local_facts C M hΩ stages).1 a' α hα
  obtain ⟨j,hj,hrow⟩ := ((S.rows g).permutation a' ha n hn α hα).total (zero C M) hz
  have hmove := smul_literal_rowName C M S stages.graph pool g top hTop ha hn hα hz hj hrow
  let c := Name.val F (familyName C M top a' α Ω)
  let b := Name.val F (blockName C M top a' n α)
  let y := Name.val F (rowName C M top a' n j α)
  refine ⟨c,b,y,(globalFamily_pair_iff C M stages.graph top Ω htop a' c).mpr ⟨ha,rfl⟩,
    (familyName_val C M top a' α Ω htop _).mpr ⟨n,hn,rfl⟩,
    (translated_value C M true stages.graph g top hTop Ω n (zero C M) htop _).mpr ⟨a',ha,?_⟩,
    (blockName_val C M top a' n α htop y).mpr ⟨j,hj,rfl⟩⟩
  change ZFSet.pair a y=ZFSet.pair a (Name.val F (g • rowName C M top a' n (zero C M) α))
  rw [hmove]

#print axioms translated_functional
#print axioms translated_selector_rank_le
#print axioms selector_tail_agrees
#print axioms translated_actual_selects

end
end KYGroundModel.PriorSelectorTail
