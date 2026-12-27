import KYPriorEastonFresh
import KYPriorEastonTwoEntries
import KYPriorOrdinalShift

set_option maxHeartbeats 650000

/-! The local opposing-bit extension in the literal prior-ground
forcing. No ordinary generic is constructed or used. -/
namespace KYGroundModel.PriorEastonOpposingBits

open KYForcingNames GroundDischarge GroundHS GroundOrbit
open PriorEastonConditions PriorEastonAction PriorEastonTransposition
open PriorEastonRows (Rows)
open PriorEastonAssembly (zero one bits StageData)
open PriorEastonStages PriorEastonFresh PriorEastonTwoEntries
open PriorEastonSupport (FixesBelow)
open CriticalSentenceParts (GraphFunction)
open KYFinalRank (ωSet natSet mem_ωSet)
open scoped Classical
noncomputable section
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def Agrees (p q : T) : Prop :=
  ∀ x k u d b b' : T, tuple x.val k.val u.val d.val b.val∈p.val →
    tuple x.val k.val u.val d.val b'.val∈q.val → b=b'

def ExactCompatibleUnion (A W L Bit R : T) : Prop :=
  ∀ p q : T, Condition C p A W L Bit R → Condition C q A W L Bit R →
    Agrees C p q → ∃ r : T, Condition C r A W L Bit R ∧ r.val=p.val∪q.val

theorem stage_local_facts {Ω K A L R : T} (hΩ : Ω.val=ωSet) (hS : StageData C Ω K A L R) :
    (∀ x β : T, ZFSet.pair x.val β.val∈L.val → (zero C M).val∈β.val) ∧
    (∀ δ : T, δ.val∈R.val → (zero C M).val∈δ.val) ∧
    (∀ x β : T, ZFSet.pair x.val β.val∈L.val →
      Cardinal C β ∧ Ω.val∈β.val ∧ (bits C M).val∈β.val) := by
  have zω : (zero C M).val∈Ω.val := hΩ.symm ▸ (mem_ωSet _).2 ⟨0,natSet_zero.symm⟩
  have h1 : natSet.{u} 1 = ({(∅ : ZFSet.{u})} : ZFSet.{u}) := by
    rw [show (1 : ℕ) = 0+1 from rfl,natSet_succ,natSet_zero]
    ext z
    simp
  have h2 : natSet.{u} 2 = (bits C M).val := by
    rw [show (2 : ℕ) = 1+1 from rfl,natSet_succ,h1]
    change insert ({(∅ : ZFSet.{u})} : ZFSet.{u}) {(∅ : ZFSet.{u})} =
      ({(∅ : ZFSet.{u}),{(∅ : ZFSet.{u})}} : ZFSet.{u})
    ext z
    rw [ZFSet.mem_insert_iff,ZFSet.mem_singleton,ZFSet.mem_pair,or_comm]
  have twoω : (bits C M).val∈Ω.val := hΩ.symm ▸ (mem_ωSet _).2 ⟨2,h2.symm⟩
  have facts (x β : T) (he : ZFSet.pair x.val β.val∈L.val) :
      Cardinal C β ∧ Ω.val∈β.val := by
    obtain ⟨hx,hβ⟩ := (hS.successor x β).mp he
    obtain ⟨_,hxI,_⟩ := (hS.active x).mp hx
    exact ⟨hβ.2.1,hβ.2.1.1.mem_trans hxI.1 hβ.2.2.1⟩
  refine ⟨fun x β h => (facts x β h).1.1.mem_trans zω (facts x β h).2,?_ ,?_⟩
  · intro δ hδ
    obtain ⟨_,ho,hd⟩ := (hS.cutoff δ).1 hδ
    exact ho.elim (fun he => he ▸ zω) (fun hm => hd.1.1.mem_trans zω hm)
  · intro x β h
    have f := facts x β h
    exact ⟨f.1,f.2,f.1.1.mem_trans twoω f.2⟩

include M in
/-- A literal row move does not affect the column coordinate. -/
theorem fresh_column_in_image {a d p q g z : T}
    (hI : Image C g z p q)
    (hfresh : ∀ n i b : T, tuple a.val n.val i.val d.val b.val∉p.val) :
    ∀ n i b : T, tuple a.val n.val i.val d.val b.val∉q.val := by
  intro n i b h
  obtain ⟨x,hx,a',n',i',j',d',b',he,he',_⟩ := (hI (entry C M a n i d b)).mp h
  obtain ⟨ha,hn,_,hd,hb⟩ := tuple_inj C he'
  exact hfresh n i' b (ha ▸ hn ▸ hd ▸ hb ▸ he ▸ hx)

theorem sparse_writes_agree {p a n i j d : T}
    (hfresh : ∀ n i b : T, tuple a.val n.val i.val d.val b.val∉p.val) :
    Agrees C p (doubleton C M (entry C M a n i d (zero C M))
      (entry C M a n j d (one C M))) := by
  intro x k u e b c hb hc
  rcases (mem_doubleton C M _ _ (entry C M x k u e c)).mp hc with h|h
  · obtain ⟨hx,hk,_,he,_⟩ := tuple_inj C (congrArg Subtype.val h)
    exact (hfresh n u b (hx ▸ hk ▸ he ▸ hb)).elim
  · obtain ⟨hx,hk,_,he,_⟩ := tuple_inj C (congrArg Subtype.val h)
    exact (hfresh n u b (hx ▸ hk ▸ he ▸ hb)).elim

/-- For any nominated row, form the actual support-preserving sparse
transposition, its image of p, and a common stronger literal condition
writing opposite bits at a shared previously unused column. -/
theorem two_row_opposing_extension {Ω K A L R p a α n i k : T}
    (hΩ : Ω.val=ωSet) (hK : K.val.IsOrdinal) (hS : StageData C Ω K A L R)
    (merge : ExactCompatibleUnion C A Ω L (bits C M) R)
    (hP : Condition C p A Ω L (bits C M) R)
    (ha : a.val∈A.val) (hLα : ZFSet.pair a.val α.val∈L.val)
    (hn : n.val∈Ω.val) (hi : i.val∈α.val) (hk : n.val∉k.val) :
    ∃ j d g q r : T, j.val∈α.val ∧ j≠i ∧ d.val∈α.val ∧
      g=swapCode C M a n i j ∧ Condition C g A Ω L (bits C M) R ∧
      Rows C g A Ω L (zero C M) ∧ FixesBelow C g k ∧
      Condition C q A Ω L (bits C M) R ∧ Image C g (zero C M) p q ∧
      Condition C r A Ω L (bits C M) R ∧ p.val ⊆ r.val ∧ q.val ⊆ r.val ∧
      tuple a.val n.val i.val d.val (zero C M).val∈r.val ∧
      tuple a.val n.val j.val d.val (one C M).val∈r.val := by
  obtain ⟨hZero,hCut,hfacts⟩ := stage_local_facts C M hΩ hS
  obtain ⟨hα,hΩα,hTwo⟩ := hfacts a α hLα
  have hsucc := PriorOrdinalShift.internal_cardinal_succ_closed C (M:=M) Ω α hΩ hΩα hα
  obtain ⟨j,hj,hne,hjFresh⟩ :=
    fresh_other_at_stage C M false (fixed:=i) hP hS.graph ha hLα hα hsucc
  have freshJ (d b : T) : tuple a.val n.val j.val d.val b.val∉p.val := hjFresh n j d b rfl
  let g := swapCode C M a n i j
  have hg := swapCode_condition C M hS.graph hZero hCut ha hn hLα hTwo hi hj hne.symm
  have grow := swapCode_rows C M (W:=Ω) (n:=n) hS.graph hLα hi hj hne.symm
  have gfix := swapCode_fixesBelow C M (a:=a) (i:=i) (j:=j) k hk
  obtain ⟨q,⟨hq,img⟩,_⟩ := action_closure C (M:=M) hS.graph hK hg grow hP
  obtain ⟨s,hs,hsEQ⟩ := merge p q hP hq (agrees_with_swap_image C M hP.functional hne.symm freshJ img)
  obtain ⟨d,hd,hFresh⟩ := fresh_at_stage C M true hP hS.graph ha hLα hα
  have freshP (n i b : T) : tuple a.val n.val i.val d.val b.val∉p.val :=
    hFresh n i d b rfl
  have freshQ := fresh_column_in_image C M img freshP
  have freshS (n i b : T) : tuple a.val n.val i.val d.val b.val∉s.val := by
    rw [hsEQ,ZFSet.mem_union]
    exact fun h => h.elim (freshP n i b) (freshQ n i b)
  let w := doubleton C M (entry C M a n i d (zero C M)) (entry C M a n j d (one C M))
  have hw := oppositeCode_condition C M hS.graph hZero hCut ha hn hLα hTwo hi hj hne.symm hd
  obtain ⟨r,hr,hrEQ⟩ := merge s w hs hw (sparse_writes_agree C M freshS)
  refine ⟨j,d,g,q,r,hj,hne,hd,rfl,hg,grow,gfix,hq,img,hr,?_,?_,?_,?_⟩
  · intro x hx
    rw [hrEQ,ZFSet.mem_union,hsEQ,ZFSet.mem_union]
    exact .inl (.inl hx)
  · intro x hx
    rw [hrEQ,ZFSet.mem_union,hsEQ,ZFSet.mem_union]
    exact .inl (.inr hx)
  · rw [hrEQ,ZFSet.mem_union]
    exact .inr (ZFSet.mem_pair.mpr (.inl rfl))
  · rw [hrEQ,ZFSet.mem_union]
    exact .inr (ZFSet.mem_pair.mpr (.inr rfl))

#print axioms two_row_opposing_extension

end
end KYGroundModel.PriorEastonOpposingBits
