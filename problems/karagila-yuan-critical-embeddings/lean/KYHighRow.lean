import KYConcreteHighCoordinate

/-! A moving critical ordinal and the unbounded coordinate family supply
the actual high coordinate *and its row* needed by the guarded-graph
assembly. Neither is postulated by the theorem below. -/
namespace KYFinalRank
open FirstOrder
open scoped FirstOrder

universe u

theorem high_row_from_critical {W N : Set ZFSet.{u}} {κ : Ordinal.{u}}
    (hW : TransitivePart W) (hN : TransitivePart N)
    (e : rankPart W κ ↪ₑ[memLanguage] N)
    (A K C f i : rankPart W κ) (hK : K.val = κ.toZFSet) (hMove : (e K).val ≠ K.val)
    (hFix : ∀ (b : rankPart W κ) (β : Ordinal.{u}), β < κ →
      b.val = β.toZFSet → (e b).val = b.val)
    (hSub : A.val ⊆ K.val) (hCof : UnboundedIn A.val K.val)
    (hSel : SelectsAtEveryCoord A.val C.val f.val i.val) :
    ∃ (ζ : Ordinal.{u}) (η : N) (d : ZFSet.{u}),
      η.val ∈ (e A).val ∧ η.val = ζ.toZFSet ∧ κ ≤ ζ ∧
      ZFSet.pair η.val d ∈ (e C).val := by
  obtain ⟨ζ,η,hη,ho,hhigh⟩ :=
    high_coordinate_from_critical hW hN e A K hK hMove hFix hSub hCof
  obtain ⟨d, _, _, hd, _, _, _⟩ :=
    elementary_actual_selector (rankPart_trans hW) hN e A C f i hSel η.val hη
  exact ⟨ζ,η,d,hη,ho,hhigh,hd⟩

open KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open Cardinal KYEastonCohen

theorem coordinateSet_subset (stage : A → Ordinal.{u}) {κ : Ordinal.{u}}
    (hStage : ∀ a, stage a < κ) :
    coordinateSet stage ⊆ κ.toZFSet := by
  intro z hz
  obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp hz
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hStage a)

theorem coordinateSet_unbounded (stage : A → Ordinal.{u}) {κ : Ordinal.{u}}
    (cof : ∀ β < κ, ∃ a, β < stage a) :
    UnboundedIn (coordinateSet stage) κ.toZFSet := by
  intro z hz
  obtain ⟨β,hβ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
  obtain ⟨a,ha⟩ := cof β hβ
  exact ⟨stageCode stage a,ZFSet.mem_range.mpr ⟨a,rfl⟩,
    Or.inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)⟩

#print axioms high_row_from_critical
#print axioms coordinateSet_unbounded

end KYFinalRank
