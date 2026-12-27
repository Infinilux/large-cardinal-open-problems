import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular

/-! The inaccessible/non-Mahlo coordinate set used in the Easton construction.
The convention for Mahlo here is a strongly inaccessible cardinal with stationary
strongly inaccessible cardinals below it. -/

namespace KaragilaYuan.MahloStages
open Cardinal Ordinal Order Set
open scoped Classical

universe u

/-- Actual initial ordinals of strongly inaccessible cardinals inside the κ-ordinal,
not all ordinals whose cardinality happens to be inaccessible. -/
def inaccessibleStages (κ : Cardinal.{u}) : Set κ.ord.ToType :=
  {a | ∃ μ : Cardinal.{u}, μ.IsInaccessible ∧ a.toOrd.1 = μ.ord}

/-- Strong Mahloness, phrased with stationary inaccessible cardinals below κ. -/
def StationaryInaccessibleMahlo (κ : Cardinal.{u}) : Prop :=
  κ.IsInaccessible ∧ IsStationary (inaccessibleStages κ)

/-- The exact ground coordinate set (as a set of cardinals). -/
def activeStages (κ : Cardinal.{u}) : Set Cardinal.{u} :=
  {μ | μ < κ ∧ μ.IsInaccessible ∧ ¬ StationaryInaccessibleMahlo μ}

/-- At a Mahlo cardinal, inaccessible cardinals occur strictly above every smaller
cardinal. The step to the next cardinal is justified by the limit property. -/
theorem inaccessible_unbounded_of_mahlo {κ : Cardinal.{u}}
    (h : StationaryInaccessibleMahlo κ) :
    ∀ a < κ, ∃ c, a < c ∧ c < κ ∧ c.IsInaccessible := by
  intro a ha
  have hs : Order.succ a < κ := h.1.isSuccLimit.succ_lt ha
  let i : κ.ord.ToType := Ordinal.ToType.mk ⟨(Order.succ a).ord, Cardinal.ord_lt_ord.mpr hs⟩
  obtain ⟨j, ⟨c, hc, hj⟩, hij⟩ := h.2.isCofinal i
  have hsc : Order.succ a ≤ c := by
    apply Cardinal.ord_le_ord.mp
    rw [← hj]
    have he : i.toOrd ≤ j.toOrd := Ordinal.ToType.mk.symm.monotone hij
    have hi : i.toOrd = ⟨(Order.succ a).ord, Cardinal.ord_lt_ord.mpr hs⟩ :=
      Ordinal.ToType.mk.symm_apply_apply _
    rw [hi] at he
    exact he
  have hcκ : c < κ := Cardinal.ord_lt_ord.mp (hj ▸ (mem_Iio.mp j.toOrd.2))
  exact ⟨c, (lt_succ _).trans_le hsc, hcκ, hc⟩

/-- The least inaccessible above a bound is not itself Mahlo: otherwise the same
bound has a still smaller inaccessible below that candidate. -/
theorem activeStages_unbounded_of_inaccessible_unbounded {κ : Cardinal.{u}}
    (h : ∀ a < κ, ∃ c, a < c ∧ c < κ ∧ c.IsInaccessible) :
    ∀ a < κ, ∃ c ∈ activeStages κ, a < c := by
  intro a ha
  let S : Set Cardinal.{u} := {c | a < c ∧ c < κ ∧ c.IsInaccessible}
  obtain ⟨b, hb⟩ := h a ha
  obtain ⟨c, hc, hmin⟩ := wellFounded_lt.has_min S (show S.Nonempty from ⟨b,hb⟩)
  refine ⟨c, ⟨hc.2.1, hc.2.2, fun hm => ?_⟩, hc.1⟩
  obtain ⟨d, had, hdc, hd⟩ := inaccessible_unbounded_of_mahlo hm a hc.1
  exact hmin d ⟨had, hdc.trans hc.2.1, hd⟩ hdc

theorem activeStages_unbounded_of_mahlo {κ : Cardinal.{u}} (h : StationaryInaccessibleMahlo κ) :
    ∀ a < κ, ∃ c ∈ activeStages κ, a < c :=
  activeStages_unbounded_of_inaccessible_unbounded (inaccessible_unbounded_of_mahlo h)

/-- The exact no-coordinate-at-κ side condition used by the Easton split:
if the evaluating universe sees κ as Mahlo, its inaccessible/non-Mahlo stage set
does not contain κ, even when the ambient cutoff is strictly above κ. -/
theorem not_mem_activeStages_of_mahlo {κ Θ : Cardinal.{u}}
    (h : StationaryInaccessibleMahlo κ) : κ ∉ activeStages Θ :=
  fun ha => ha.2.2 h

theorem absent_ordinal_stage_of_mahlo {κ Θ : Cardinal.{u}}
    (h : StationaryInaccessibleMahlo κ) :
    ∀ a : activeStages Θ, a.1.ord ≠ κ.ord := by
  intro a ha
  have he : a.1 = κ := Cardinal.ord_injective ha
  exact not_mem_activeStages_of_mahlo h (he ▸ a.2)

#print axioms KaragilaYuan.MahloStages.activeStages_unbounded_of_mahlo
#print axioms KaragilaYuan.MahloStages.absent_ordinal_stage_of_mahlo

end KaragilaYuan.MahloStages
