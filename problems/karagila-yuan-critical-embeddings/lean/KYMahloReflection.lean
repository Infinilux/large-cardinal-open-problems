import KYNormalMeasureMahlo
import Mathlib.Order.Bounds.OrderIso

/-! Direct normal-measure reflection of a measure-one stationary set.
This supplies the actual almost-everywhere absence of the critical
coordinate from the Karagila–Yuan active stage set. -/
namespace KaragilaYuan.MahloReflection
open Cardinal Ordinal Order Filter Set
open KaragilaYuan.GroundUltrapower KaragilaYuan.MahloStages
open KaragilaYuan.NormalMeasureMahlo
open scoped Classical

universe u

section Reflection

variable {L : Type u} [LinearOrder L] (U : Ultrafilter L)

def Hit (C : (a : L) → Set (Iio a)) (a b : L) : Prop :=
  ∃ h : b < a, (⟨b,h⟩ : Iio a) ∈ C a

/-- For a measure-one family of clubs below individual indices, the ordinals
which belong to almost every local club form a global club. -/
theorem club_of_measure_one_local_clubs {κ : Cardinal.{u}}
    (complete : CompleteBelow U κ) (tails : ContainsTails U) (normal : PressingDown U)
    (small : ∀ b : L, #(Iic b) < κ) (C : (a : L) → Set (Iio a))
    (localclub : ∀ᶠ a in (U : Filter L), IsClub (C a)) :
    IsClub {b : L | ∀ᶠ a in (U : Filter L), Hit C a b} := by
  constructor
  · intro S hS hne _ b hlub
    have hsize : #S < κ :=
      (Cardinal.mk_le_mk_of_subset (show S ⊆ Iic b from hlub.1)).trans_lt (small b)
    have hall : ∀ᶠ a in (U : Filter L), ∀ s : S, Hit C a s.val := by
      have E := complete S hsize (fun s => {a | Hit C a s.val}) (fun s => hS s.property)
      exact Filter.mem_of_superset E (fun _ ha => Set.mem_iInter.mp ha)
    filter_upwards [hall, tails b, localclub] with a ha hab hclub
    let f (s : S) : Iio a := ⟨s.val,(hlub.1 s.property).trans_lt hab⟩
    have hf : Set.range f ⊆ C a := by
      rintro _ ⟨s,rfl⟩
      obtain ⟨_,hs⟩ := ha s
      exact hs
    have hsne : (Set.range f).Nonempty := by
      obtain ⟨s,hs⟩ := hne
      exact ⟨f ⟨s,hs⟩,⟨_,rfl⟩⟩
    have hlub' : IsLUB (Set.range f) (⟨b,hab⟩ : Iio a) := by
      refine ⟨?_,?_⟩
      · rintro _ ⟨s,rfl⟩
        exact hlub.1 s.property
      · intro c hc
        apply hlub.2
        intro s hs
        exact hc ⟨⟨s,hs⟩,rfl⟩
    exact ⟨hab,hclub.isLUB_mem hf hsne hlub'⟩
  · intro b
    let A (a : L) := ∃ c, b ≤ c ∧ Hit C a c
    have hA : ∀ᶠ a in (U : Filter L), A a := by
      filter_upwards [tails b, localclub] with a ha hC
      obtain ⟨c,hc,hbc⟩ := hC.isCofinal ⟨b,ha⟩
      exact ⟨c.val,hbc,c.property,hc⟩
    let f (a : L) : L := if h : A a then h.choose else a
    have hf : ∀ᶠ a in (U : Filter L), b ≤ f a ∧ Hit C a (f a) := by
      filter_upwards [hA] with a ha
      unfold f
      rw [dite_eq_left ha]
      exact ha.choose_spec
    obtain ⟨c,hc⟩ := normal f (hf.mono (fun _ ha => ha.2.choose))
    have he : ∀ᶠ a in (U : Filter L), b ≤ c ∧ Hit C a c := by
      filter_upwards [hf,hc] with a ha heq
      exact heq ▸ ha
    refine ⟨c,he.mono (fun _ h => h.2),?_⟩
    obtain ⟨a,ha⟩ := he.exists
    exact ha.1

/-- A normal measure reflects each of its own measure-one sets to
stationary subsets of almost all proper initial segments. -/
theorem eventually_stationary_restriction
    [WellFoundedLT L] [NoMaxOrder L] [Nonempty L] {κ : Cardinal.{u}}
    (complete : CompleteBelow U κ) (tails : ContainsTails U) (normal : PressingDown U)
    (small : ∀ b : L, #(Iic b) < κ) {S : Set L} (hS : S ∈ (U : Filter L)) :
    ∀ᶠ a in (U : Filter L), IsStationary (Subtype.val ⁻¹' S : Set (Iio a)) := by
  by_contra h
  have hn : ∀ᶠ a in (U : Filter L), ¬ IsStationary (Subtype.val ⁻¹' S : Set (Iio a)) :=
    U.eventually_not.mpr h
  let Bad (a : L) (C : Set (Iio a)) := IsClub C ∧ Disjoint (Subtype.val ⁻¹' S) C
  let C (a : L) : Set (Iio a) := if h : ∃ C, Bad a C then h.choose else univ
  have hC : ∀ᶠ a in (U : Filter L), Bad a (C a) := by
    filter_upwards [hn] with a ha
    have h' : ∃ C, Bad a C := not_isStationary_iff.mp ha
    unfold C
    rw [dite_eq_left h']
    exact h'.choose_spec
  let V : Set L := {b | ∀ᶠ a in (U : Filter L), Hit C a b}
  have hV : IsClub V := club_of_measure_one_local_clubs U complete tails normal small C
    (hC.mono (fun _ ha => ha.1))
  have hVm := club_mem_of_pressingDown U tails normal hV
  obtain ⟨b,hbS,hbV⟩ := Filter.nonempty_of_mem (Filter.inter_mem hS hVm)
  have hbad : ∀ᶠ a in (U : Filter L), False := by
    filter_upwards [hC, hbV] with a ha hb
    obtain ⟨hab, hbC⟩ := hb
    exact Set.disjoint_left.mp ha.2 (show (⟨b,hab⟩ : Iio a) ∈ Subtype.val ⁻¹' S from hbS) hbC
  exact hbad.exists.choose_spec

end Reflection

section Actual

private noncomputable def ix {o : Ordinal.{u}} (a : o.ToType) : Ordinal.{u} := a.toOrd.val

@[simp] private theorem ix_mk {o b : Ordinal.{u}} (hb : b < o) :
    ix (Ordinal.ToType.mk ⟨b,hb⟩ : o.ToType) = b :=
  congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)

private theorem ix_lt {o : Ordinal.{u}} (a : o.ToType) : ix a < o := a.toOrd.property

private theorem ix_lt_iff {o : Ordinal.{u}} {a b : o.ToType} : ix a < ix b ↔ a < b :=
  Ordinal.ToType.mk.symm.lt_iff_lt

private theorem ix_le_iff {o : Ordinal.{u}} {a b : o.ToType} : ix a ≤ ix b ↔ a ≤ b :=
  Ordinal.ToType.mk.symm.le_iff_le

private theorem ix_inj {o : Ordinal.{u}} :
    Function.Injective (ix : o.ToType → Ordinal.{u}) :=
  fun _ _ h => Ordinal.ToType.mk.symm.injective (Subtype.ext h)

private noncomputable def initialIso {o : Ordinal.{u}} (a : o.ToType) :
    (ix a).ToType ≃o Iio a where
  toFun b := ⟨Ordinal.ToType.mk ⟨ix b,(ix_lt b).trans (ix_lt a)⟩,
    ix_lt_iff.mp (by rw [ix_mk]; exact ix_lt b)⟩
  invFun b := Ordinal.ToType.mk ⟨ix b.val, ix_lt_iff.mpr b.property⟩
  left_inv b := ix_inj (by rw [ix_mk,ix_mk])
  right_inv b := Subtype.ext (ix_inj (by rw [ix_mk,ix_mk]))
  map_rel_iff' := by
    intro b c
    change (Ordinal.ToType.mk ⟨ix b,_⟩ : o.ToType) ≤ Ordinal.ToType.mk ⟨ix c,_⟩ ↔ b ≤ c
    rw [← ix_le_iff (o := o),ix_mk,ix_mk,ix_le_iff]

private theorem smallIic {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (a : κ.ord.ToType) :
    #(Iic a) < κ := by
  let e : (Iic a) ↪ (Order.succ (ix a)).ToType :=
    ⟨fun b => Ordinal.ToType.mk ⟨ix b.val,
      (ix_le_iff.mpr b.property).trans_lt (lt_succ _)⟩,
      fun b c h => Subtype.ext (ix_inj (by
        have h' := congrArg ix h
        rw [ix_mk,ix_mk] at h'
        exact h'))⟩
  refine (Cardinal.mk_le_of_injective e.injective).trans_lt ?_
  rw [Cardinal.mk_toType]
  exact Cardinal.lt_ord.mp ((Cardinal.isSuccLimit_ord hκ).succ_lt (ix_lt a))

private theorem club_map_iso {α β : Type u} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) {C : Set α} (hC : IsClub C) : IsClub (e '' C) := by
  refine ⟨?_,e.map_isCofinal hC.isCofinal⟩
  intro S hS hne _ b hb
  have ht : e.symm '' S ⊆ C := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hS hz
    simpa using hx
  have hm := hC.isLUB_mem ht (hne.image e.symm) (e.symm.isLUB_image'.mpr hb)
  exact ⟨e.symm b,hm,e.apply_symm_apply b⟩

private theorem stationary_preimage_iso {α β : Type u} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) {S : Set β} (hS : IsStationary S) : IsStationary (e ⁻¹' S) := by
  intro C hC
  obtain ⟨y,hyS,⟨x,hx,rfl⟩⟩ := hS (club_map_iso e hC)
  exact ⟨x,hyS,hx⟩

private def inaccBelow (o : Ordinal.{u}) : Set o.ToType :=
  {a | ∃ μ : Cardinal.{u}, μ.IsInaccessible ∧ ix a = μ.ord}

/-- The normal measure concentrates on initial ordinals of Mahlo cardinals,
not merely on inaccessibles. -/
theorem eventually_mahlo {κ : Cardinal.{u}} (U : Ultrafilter (κ.ord.ToType))
    (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
    (hsing : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (hn : PressingDown U) :
    ∀ᶠ a in (U : Filter (κ.ord.ToType)),
      ∃ μ : Cardinal.{u}, StationaryInaccessibleMahlo μ ∧ a.toOrd.val = μ.ord := by
  have : Nonempty κ.ord.ToType := ⟨Ordinal.ToType.mk ⟨0,
    Cardinal.ord_pos.mpr (aleph0_pos.trans hκ)⟩⟩
  have : NoMaxOrder κ.ord.ToType := by
    refine ⟨fun a => ?_⟩
    have hh := (Cardinal.isSuccLimit_ord hκ.le).succ_lt (ix_lt a)
    refine ⟨Ordinal.ToType.mk ⟨_,hh⟩,ix_lt_iff.mp ?_⟩
    rw [ix_mk]
    exact lt_succ _
  have tails := containsTails_of_completeBelow hκ.le U hc hsing
  have hI := inaccessibleStages_mem U hκ hc hsing hn
  have hR := eventually_stationary_restriction U hc tails hn (smallIic hκ.le) hI
  filter_upwards [hI,hR] with a ha hr
  obtain ⟨μ,hμ,he⟩ := ha
  have h₀ := stationary_preimage_iso (initialIso a) hr
  have h₁ : IsStationary (inaccBelow (ix a)) := by
    apply h₀.mono
    intro b hb
    obtain ⟨ν,hν,he'⟩ := hb
    change ix (Ordinal.ToType.mk ⟨ix b,_⟩ : κ.ord.ToType) = ν.ord at he'
    rw [ix_mk] at he'
    exact ⟨ν,hν,he'⟩
  exact ⟨μ,⟨hμ,show IsStationary (inaccBelow μ.ord) from he ▸ h₁⟩,he⟩

theorem eventually_avoids_active_ord {κ : Cardinal.{u}} (U : Ultrafilter (κ.ord.ToType))
    (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
    (hsing : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (hn : PressingDown U) :
    ∀ᶠ a in (U : Filter (κ.ord.ToType)),
      ∀ μ ∈ activeStages κ, a.toOrd.val ≠ μ.ord := by
  filter_upwards [eventually_mahlo U hκ hc hsing hn] with a ha
  obtain ⟨ν,hν,he⟩ := ha
  intro μ hμ hEq
  have h := Cardinal.ord_injective (he.symm.trans hEq)
  exact not_mem_activeStages_of_mahlo hν (h.symm ▸ hμ)

end Actual

#print axioms eventually_mahlo
#print axioms eventually_avoids_active_ord
#print axioms club_of_measure_one_local_clubs
#print axioms eventually_stationary_restriction

end KaragilaYuan.MahloReflection
