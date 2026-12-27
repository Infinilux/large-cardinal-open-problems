import KYNormalMeasureMahlo

/-! Normalization of a κ-complete nonprincipal ultrafilter by pushing forward
along a representative of the least ultrapower ordinal above all constants. -/

namespace KaragilaYuan.NormalizeMeasure

open Cardinal Ordinal Order Filter Set
open KaragilaYuan.GroundUltrapower
open scoped Classical

universe u

variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)

local notation "I" => κ.ord.ToType
local notation "F" => (U : Filter I)
local notation "G" => Germ F I

private theorem germ_lt_iff (f g : I → I) :
    (Germ.ofFun f : G) < Germ.ofFun g ↔ ∀ᶠ a in F, f a < g a := by
  rw [lt_iff_le_not_ge, Germ.coe_le, Germ.coe_le]
  constructor
  · rintro ⟨_, h⟩
    exact (U.eventually_not.mpr h).mono (fun _ hi => lt_of_not_ge hi)
  · intro h
    exact ⟨h.mono (fun _ hi => hi.le),
      U.eventually_not.mp (h.mono (fun _ hi => not_le_of_gt hi))⟩

private theorem germ_wellFounded (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ) :
    WellFounded ((· < ·) : G → G → Prop) := by
  refine (wellFounded_internalMem U ((· < ·) : I → I → Prop)
    wellFounded_lt hκ hc).mono ?_
  intro x y
  refine Germ.inductionOn x (fun f => ?_)
  refine Germ.inductionOn y (fun g h => ?_)
  exact (germ_lt_iff U f g).mp h

private theorem small_closed_initial (hκ : ℵ₀ ≤ κ) (i : I) : #(Iic i) < κ := by
  have hIio : #(Iio i) < κ := by
    have h := Cardinal.mk_Iio_lt i (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    rwa [Cardinal.mk_ord_toType] at h
  have he : Iic i = insert i (Iio i) := by
    ext j
    simp only [mem_Iic, mem_insert_iff, mem_Iio]
    exact le_iff_eq_or_lt
  rw [he]
  exact Cardinal.mk_insert_le.trans_lt
    (Cardinal.add_lt_of_lt hκ hIio (Cardinal.one_lt_aleph0.trans_le hκ))

/-- Every function bounded almost everywhere by a ground index is constant
almost everywhere. The bound need not hold on all points. -/
theorem eventually_constant_of_bounded (hκ : ℵ₀ ≤ κ) (hc : CompleteBelow U κ)
    (b : I) (g : I → I) (hg : ∀ᶠ a in F, g a ≤ b) :
    ∃ j : I, ∀ᶠ a in F, g a = j := by
  by_contra! hn
  have hb := hc (Iic b) (small_closed_initial hκ b)
    (fun j => {a | g a ≠ j.1}) (fun j => hn j.1)
  obtain ⟨a, ha, hab⟩ := Filter.nonempty_of_mem (Filter.inter_mem hg hb)
  exact (mem_iInter.mp hab ⟨g a, ha⟩) rfl

/-- The actual least germ above all constants exists by countable completeness.
Its representative is unbounded modulo the measure and minimal in the sense
needed for normalizing its pushforward. -/
theorem exists_least_unbounded_representative (hκ : ℵ₀ < κ)
    (hc : CompleteBelow U κ) (ht : ContainsTails U) :
    ∃ f : I → I, (∀ i : I, ∀ᶠ a in F, i < f a) ∧
      ∀ g : I → I, (∀ᶠ a in F, g a < f a) →
        ∃ b : I, ∀ᶠ a in F, g a ≤ b := by
  let S : Set G := {x | ∀ i : I, Germ.const i < x}
  have hN : S.Nonempty := by
    refine ⟨Germ.ofFun id, fun i => ?_⟩
    exact (germ_lt_iff U (fun _ => i) id).mpr (ht i)
  obtain ⟨m, hm, hmin⟩ := (germ_wellFounded U hκ hc).has_min S hN
  obtain ⟨f, rfl⟩ : ∃ f : I → I, Germ.ofFun f = m :=
    Germ.inductionOn m (fun f => ⟨f, rfl⟩)
  refine ⟨f, fun i => (germ_lt_iff U (fun _ => i) f).mp (hm i), ?_⟩
  intro g hg
  have hn : (Germ.ofFun g : G) ∉ S :=
    fun h => hmin _ h ((germ_lt_iff U g f).mpr hg)
  have hb : ¬ ∀ i : I, Germ.const i < (Germ.ofFun g : G) := hn
  obtain ⟨b, hb⟩ := not_forall.mp hb
  refine ⟨b, ?_⟩
  have hno : ¬ ∀ᶠ a in F, b < g a :=
    fun h => hb ((germ_lt_iff U (fun _ => b) g).mpr h)
  exact (U.eventually_not.mpr hno).mono (fun _ h => le_of_not_gt h)

/-- Pullback of a small intersection is the intersection of the pullbacks. -/
theorem completeBelow_pushforward (hc : CompleteBelow U κ) (f : I → I) :
    CompleteBelow (U.map f) κ := by
  intro J hJ S hS
  rw [Ultrafilter.coe_map, Filter.mem_map]
  rw [Set.preimage_iInter]
  exact hc J hJ (fun j => f ⁻¹' S j) (fun j => hS j)

/-- A pushforward along the minimal unbounded representative of a complete
nonprincipal ultrafilter is a complete nonprincipal normal ultrafilter. -/
theorem exists_normal_pushforward (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
    (hsing : ∀ i : I, ({i} : Set I) ∉ F) :
    ∃ f : I → I, CompleteBelow (U.map f) κ ∧
      ContainsTails (U.map f) ∧
      (∀ i : I, ({i} : Set I) ∉ (U.map f : Filter I)) ∧
      PressingDown (U.map f) := by
  have ht := containsTails_of_completeBelow hκ.le U hc hsing
  obtain ⟨f, hf, hmin⟩ := exists_least_unbounded_representative U hκ hc ht
  have htail : ContainsTails (U.map f) := fun i => hf i
  refine ⟨f, completeBelow_pushforward U hc f, htail, ?_, ?_⟩
  · intro i hi
    have heq : ∀ᶠ a in F, f a = i := hi
    obtain ⟨a, ha, hb⟩ := Filter.nonempty_of_mem (Filter.inter_mem (hf i) heq)
    exact (ne_of_gt ha) hb
  · intro g hg
    have hg' : ∀ᶠ a in F, g (f a) < f a := hg
    obtain ⟨b, hb⟩ := hmin (g ∘ f) hg'
    exact eventually_constant_of_bounded U hκ.le hc b (g ∘ f) hb


open KaragilaYuan.MahloStages KaragilaYuan.NormalMeasureMahlo

/-- Measurability in the standard typed sense, without assuming the given
measure is normal or that κ is already inaccessible. -/
def IsMeasurableCardinal (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ ∃ U : Ultrafilter κ.ord.ToType, CompleteBelow U κ ∧
    ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType)

/-- Measurability implies stationary-inaccessibles Mahloness even from a
κ-complete nonprincipal ultrafilter not initially given normal. -/
theorem stationaryInaccessibleMahlo_of_measurable (h : IsMeasurableCardinal κ) :
    StationaryInaccessibleMahlo κ := by
  obtain ⟨hκ, U, hc, hs⟩ := h
  obtain ⟨f, hcomp, _, hnprin, hnorm⟩ := exists_normal_pushforward U hκ hc hs
  exact stationaryInaccessibleMahlo_of_normal_measure (U.map f) hκ hcomp hnprin hnorm

/-- The inaccessible non-Mahlo ground stages required for Q4.1/Q4.2 are
unbounded in every measurable κ under the standard ultrafilter definition. -/
theorem activeStages_unbounded_of_measurable (h : IsMeasurableCardinal κ) :
    ∀ a < κ, ∃ c ∈ activeStages κ, a < c :=
  activeStages_unbounded_of_mahlo (stationaryInaccessibleMahlo_of_measurable h)

#print axioms KaragilaYuan.NormalizeMeasure.eventually_constant_of_bounded
#print axioms KaragilaYuan.NormalizeMeasure.exists_least_unbounded_representative
#print axioms KaragilaYuan.NormalizeMeasure.completeBelow_pushforward
#print axioms KaragilaYuan.NormalizeMeasure.exists_normal_pushforward
#print axioms KaragilaYuan.NormalizeMeasure.stationaryInaccessibleMahlo_of_measurable
#print axioms KaragilaYuan.NormalizeMeasure.activeStages_unbounded_of_measurable

end KaragilaYuan.NormalizeMeasure

