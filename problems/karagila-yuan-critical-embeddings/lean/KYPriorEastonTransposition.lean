import KYPriorEastonActionOrder
import KYPriorEastonSupport

set_option maxHeartbeats 600000

/-! The genuine two-entry sparse transposition of two prior-ground rows,
and compatibility on overlaps when one row is unused.  No ambient
cardinality bound is used anywhere. -/
namespace KYGroundModel.PriorEastonTransposition

open KYForcingNames GroundDischarge GroundHS GroundOrbit
open PriorEastonConditions PriorEastonAction
open PriorEastonRows (Rows RowValue RowPerm)
open PriorEastonAssembly (zero one bits)
open PriorEastonSupport (FixesBelow)
open CriticalSentenceParts (GraphFunction)
open scoped Classical
noncomputable section
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def entry (a n i d b : T) : T :=
  ⟨tuple a.val n.val i.val d.val b.val, rawPair_ground C M a.property
    (rawPair_ground C M n.property (rawPair_ground C M i.property
      (rawPair_ground C M d.property b.property)))⟩

def doubleton (x y : T) : T :=
  ⟨{x.val,y.val},pair_ground C M x.property y.property⟩

theorem mem_doubleton (x y z : T) :
    z.val ∈ (doubleton C M x y).val ↔ z=x ∨ z=y := by
  exact ZFSet.mem_pair.trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)

theorem zero_ne_one : zero C M ≠ one C M := by
  intro h
  have h₁ : (∅ : ZFSet.{u}) ∈ (one C M).val := ZFSet.mem_singleton.mpr rfl
  exact ZFSet.notMem_empty _ (h.symm ▸ h₁)

def swapCode (a n i j : T) : T :=
  doubleton C M (entry C M a n i j (zero C M)) (entry C M a n j i (zero C M))

theorem swapCode_iff (a n i j x k u v b : T) :
    tuple x.val k.val u.val v.val b.val ∈ (swapCode C M a n i j).val ↔
      x=a ∧ k=n ∧ b=zero C M ∧ ((u=i ∧ v=j) ∨ (u=j ∧ v=i)) := by
  rw [show tuple x.val k.val u.val v.val b.val ∈ (swapCode C M a n i j).val ↔
    (tuple x.val k.val u.val v.val b.val = tuple a.val n.val i.val j.val (zero C M).val ∨
     tuple x.val k.val u.val v.val b.val = tuple a.val n.val j.val i.val (zero C M).val) from
      ZFSet.mem_pair]
  constructor
  · rintro (h|h)
    · obtain ⟨hx,hk,hu,hv,hb⟩ := tuple_inj C h
      exact ⟨hx,hk,hb,.inl ⟨hu,hv⟩⟩
    · obtain ⟨hx,hk,hu,hv,hb⟩ := tuple_inj C h
      exact ⟨hx,hk,hb,.inr ⟨hu,hv⟩⟩
  · rintro ⟨rfl,rfl,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact .inl rfl
    · exact .inr rfl

def swapVal (a n i j x k u : T) : T :=
  if x=a ∧ k=n then if u=i then j else if u=j then i else u else u

theorem swapVal_involutive (a n i j x k : T) :
    Function.Involutive (swapVal C a n i j x k) := by
  intro u
  by_cases h : x=a ∧ k=n
  · classical
    by_cases hij : i=j
    · subst j
      by_cases hu : u=i <;> simp [swapVal,h,hu]
    · by_cases hi : u=i
      · subst u
        simp [swapVal,h,Ne.symm hij]
      · by_cases hj : u=j
        · subst u
          simp [swapVal,h,Ne.symm hij]
        · simp [swapVal,h,hi,hj]
  · simp [swapVal,h]

theorem swapCode_rowValue {a n i j : T} (hij : i≠j) (x k u v : T) :
    RowValue C (swapCode C M a n i j) (zero C M) x k u v ↔
      v=swapVal C a n i j x k u := by
  unfold RowValue
  simp only [swapCode_iff, true_and]
  by_cases ha : x=a
  · subst x
    by_cases hn : k=n
    · subst k
      by_cases hi : u=i
      · subst u
        simp [swapVal,hij]
      · by_cases hj : u=j
        · subst u
          have hji : j≠i := hij.symm
          simp [swapVal,hji]
        · simp [swapVal,hi,hj,eq_comm]
    · simp [swapVal,hn,eq_comm]
  · simp [swapVal,ha,eq_comm]

/-- The literal sparse two-tuple code really decodes to the row swap. -/
theorem swapCode_rows {A W L K a n i j α : T}
    (hL : GraphFunction L.val A.val K.val)
    (hα : ZFSet.pair a.val α.val ∈ L.val)
    (hi : i.val ∈ α.val) (hj : j.val ∈ α.val) (hij : i≠j) :
    Rows C (swapCode C M a n i j) A W L (zero C M) := by
  refine ⟨?_,?_⟩
  · intro p hp
    rcases (mem_doubleton C M _ _ _).mp hp with h|h
    · exact ⟨a,n,i,j,congrArg Subtype.val h,hij⟩
    · exact ⟨a,n,j,i,congrArg Subtype.val h,hij.symm⟩
  · intro x hx k hk β hβ
    have mem_swap (t : T) (ht : t.val∈β.val) :
        (swapVal C a n i j x k t).val ∈ β.val := by
      by_cases he : x=a ∧ k=n
      · have hβa : β=α := Subtype.ext (hL.single _ _ _ (he.1 ▸ hβ) hα)
        subst β
        by_cases hti : t=i
        · simpa [swapVal,he,hti] using hj
        · by_cases htj : t=j
          · simpa [swapVal,he,hti,htj,hij.symm] using hi
          · simpa [swapVal,he,hti,htj] using ht
      · simpa [swapVal,he] using ht
    constructor
    · intro t ht
      exact ⟨_,mem_swap t ht,(swapCode_rowValue C M hij _ _ _ _).mpr rfl⟩
    · intro t ht
      exact ⟨_,mem_swap t ht,(swapCode_rowValue C M hij _ _ _ _).mpr
        (swapVal_involutive C a n i j x k t).symm⟩
    · intro t _ u _ v _ h
      exact ((swapCode_rowValue C M hij _ _ _ _).mp h.1).trans
        ((swapCode_rowValue C M hij _ _ _ _).mp h.2).symm
    · intro t _ u _ v _ h
      exact (swapVal_involutive C a n i j x k).injective
        (((swapCode_rowValue C M hij _ _ _ _).mp h.1).symm.trans
          ((swapCode_rowValue C M hij _ _ _ _).mp h.2))


theorem swapCode_fixesBelow {a n i j : T} (k : T) (hkn : n.val ∉ k.val) :
    FixesBelow C (swapCode C M a n i j) k := by
  rintro ⟨x,m,u,v,b,hm,hp⟩
  have he := ((swapCode_iff C M a n i j x m u v b).mp hp).2.1
  exact hkn (he ▸ hm)

/-- A row unused by p cannot create conflicting entries in the
intersection with its transposed image. -/
theorem agrees_with_swap_image {p q a n i j : T} (hp : Partial C p) (hij : i≠j)
    (fresh : ∀ d b : T, tuple a.val n.val j.val d.val b.val ∉ p.val)
    (image : Image C (swapCode C M a n i j) (zero C M) p q) :
    ∀ x k u d b b' : T, tuple x.val k.val u.val d.val b.val∈p.val →
      tuple x.val k.val u.val d.val b'.val∈q.val → b=b' := by
  intro x k u d b b' hb hb'
  obtain ⟨z,hz,x',k',v,u',d',w,h₀,h₁,hr⟩ :=
    (image (entry C M x k u d b')).mp hb'
  obtain ⟨he,hk,hu,hd,hw⟩ := tuple_inj C h₁
  subst x'; subst k'; subst u'; subst d'; subst w
  have hval := (swapCode_rowValue C M hij x k v u).mp hr
  by_cases h : x=a ∧ k=n
  · obtain ⟨rfl,rfl⟩ := h
    by_cases hi : v=i
    · subst v
      have huj : u=j := by simpa [swapVal] using hval
      exact (fresh d b (huj ▸ hb)).elim
    · by_cases hj : v=j
      · exact (fresh d b' (hj ▸ h₀ ▸ hz)).elim
      · have huv : u=v := by simpa [swapVal,hi,hj] using hval
        exact hp x k u d b b' hb (huv.symm ▸ h₀ ▸ hz)
  · have huv : u=v := by simpa [swapVal, h] using hval
    exact hp x k u d b b' hb (huv.symm ▸ h₀ ▸ hz)

#print axioms swapCode_rows
#print axioms agrees_with_swap_image

end
end KYGroundModel.PriorEastonTransposition
