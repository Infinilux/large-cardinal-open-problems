import KYGroundUltrapowerCoding
import KYMahloStages
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular

/-! A normal measure on an uncountable cardinal yields an inaccessible cardinal
with a stationary set of inaccessible cardinals below it. No elementary
ultrapower or Mahloness hypothesis is used in these combinatorial arguments. -/

namespace KaragilaYuan.NormalMeasureMahlo
open Cardinal Ordinal Order Filter Set
open KaragilaYuan.GroundUltrapower KaragilaYuan.MahloStages
open scoped Classical

universe u

section ClubFilter

variable {L : Type u} [LinearOrder L] [WellFoundedLT L] [NoMaxOrder L] [Nonempty L]
variable (U : Ultrafilter L)

/-- A normal filter containing all tails contains every club set. -/
theorem club_mem_of_pressingDown (ht : ContainsTails U) (hn : PressingDown U)
    {C : Set L} (hC : IsClub C) : C ∈ (U : Filter L) := by
  by_contra hno
  obtain ⟨y, hy⟩ := hC.nonempty
  have hnC : ∀ᶠ a in (U : Filter L), a ∉ C := U.eventually_not.mpr hno
  let good (a : L) := ∃ l ∈ C, l < a ∧ ∀ z ∈ C, z ≤ a → z ≤ l
  have hgood : ∀ᶠ a in (U : Filter L), good a := by
    filter_upwards [hnC, ht y] with a ha hya
    obtain ⟨l, hl, r, -, hla, har, hbetween⟩ := hC.exists_between ⟨y, hy, hya.le⟩
    refine ⟨l, hl, hla.lt_of_ne (fun e => ha (e ▸ hl)), fun z hz hza => ?_⟩
    exact not_lt.mp (fun hlz => (not_lt_of_ge ((hbetween z hz hlz).trans hza)) har)
  let left (a : L) := if h : good a then h.choose else a
  have hlreg : ∀ᶠ a in (U : Filter L), left a < a := by
    filter_upwards [hgood] with a ha
    change (if h : good a then h.choose else a) < a
    rw [dite_eq_left ha]
    exact ha.choose_spec.2.1
  obtain ⟨l, hl⟩ := hn left hlreg
  obtain ⟨z₀, hz₀⟩ := exists_gt l
  obtain ⟨z, hzC, hzge⟩ := hC.isCofinal z₀
  have hlz : l < z := hz₀.trans_le hzge
  have hh : ∀ᶠ a in (U : Filter L), False := by
    filter_upwards [hgood, hl, ht z] with a ha hla hza
    have hh' := ha.choose_spec.2.2 z hzC hza.le
    change (if h : good a then h.choose else a) = l at hla
    rw [dite_eq_left ha] at hla
    exact (not_le_of_gt hlz) (hla ▸ hh')
  exact hh.exists.choose_spec

end ClubFilter

section GroundCardinal

variable {κ : Cardinal.{u}}
variable (U : Ultrafilter (κ.ord.ToType))

/-- Completeness and the tail property already force regularity of κ. -/
theorem regular_of_complete_tails (hκ : ℵ₀ ≤ κ) (hc : CompleteBelow U κ) (ht : ContainsTails U) :
    κ.IsRegular := by
  refine ⟨hκ, ?_⟩
  by_contra! h
  obtain ⟨S, hS, hcard⟩ := Order.exists_cof_eq (κ.ord.ToType)
  have hsmall : #S < κ := by rwa [hcard, Ordinal.cof_toType]
  have hlarge := hc S hsmall (fun j => Set.Ioi j.1) (fun j => ht j.1)
  obtain ⟨a, ha⟩ := Filter.nonempty_of_mem hlarge
  obtain ⟨b, hb, hba⟩ := hS a
  exact (not_lt_of_ge hba) (mem_iInter.mp ha ⟨b, hb⟩)

/-- Completeness and nonprincipality force κ to be a strong pre-limit:
an injection into a smaller powerset would be constant almost everywhere. -/
theorem strongPrelimit_of_complete_nonprincipal (hc : CompleteBelow U κ)
    (hn : ∀ i : (κ.ord.ToType), ({i} : Set (κ.ord.ToType)) ∉ (U : Filter (κ.ord.ToType))) : IsStrongPrelimit κ := by
  intro c hcκ
  by_contra! h
  have hmk : #(κ.ord.ToType) ≤ #(Set c.ord.ToType) := by
    rwa [Cardinal.mk_ord_toType, Cardinal.mk_set, Cardinal.mk_ord_toType]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hmk
  let S : Set c.ord.ToType := {x | ∀ᶠ a in (U : Filter (κ.ord.ToType)), x ∈ e a}
  have hagree (x : c.ord.ToType) : ∀ᶠ a in (U : Filter (κ.ord.ToType)), x ∈ e a ↔ x ∈ S := by
    by_cases hS : x ∈ S
    · exact hS.mono (fun _ hx => iff_of_true hx hS)
    · have hneg : ∀ᶠ a in (U : Filter (κ.ord.ToType)), x ∉ e a := U.eventually_not.mpr hS
      exact hneg.mono (fun _ hx => iff_of_false hx hS)
  have hsmall : #(c.ord.ToType) < κ := by rwa [Cardinal.mk_ord_toType]
  have hG := hc c.ord.ToType hsmall (fun x => {a | x ∈ e a ↔ x ∈ S}) hagree
  obtain ⟨b, hb⟩ := Filter.nonempty_of_mem hG
  apply hn b
  refine mem_of_superset hG (fun a ha => ?_)
  have heq : e a = e b := by
    ext x
    exact (mem_iInter.mp ha x).trans (mem_iInter.mp hb x).symm
  exact e.injective heq

/-- Hence an uncountable κ carrying a κ-complete nonprincipal ultrafilter
is already strongly inaccessible, explained here without set-theoretic Łoś. -/
theorem inaccessible_of_complete_nonprincipal (hκ : ℵ₀ < κ)
    (hc : CompleteBelow U κ) (hn : ∀ i : (κ.ord.ToType), ({i} : Set (κ.ord.ToType)) ∉ (U : Filter (κ.ord.ToType))) :
    κ.IsInaccessible := by
  have ht := containsTails_of_completeBelow hκ.le U hc hn
  exact ⟨hκ, (regular_of_complete_tails U hκ.le hc ht).le_cof_ord,
    strongPrelimit_of_complete_nonprincipal U hc hn⟩

end GroundCardinal

section MeasureOneInaccessibles

variable {κ : Cardinal.{u}}
variable (U : Ultrafilter (κ.ord.ToType))

private noncomputable def ix (a : (κ.ord.ToType)) : Ordinal.{u} := a.toOrd.1

private theorem ix_lt_bound (a : (κ.ord.ToType)) : ix a < κ.ord := mem_Iio.mp a.toOrd.2

private theorem ix_lt_iff {a b : (κ.ord.ToType)} : ix a < ix b ↔ a < b :=
  Ordinal.ToType.mk.symm.lt_iff_lt

private theorem ix_le_iff {a b : (κ.ord.ToType)} : ix a ≤ ix b ↔ a ≤ b :=
  Ordinal.ToType.mk.symm.le_iff_le

private theorem ix_mk {x : Ordinal.{u}} (hx : x < κ.ord) :
    ix (Ordinal.ToType.mk ⟨x, hx⟩ : (κ.ord.ToType)) = x :=
  congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)

private theorem exists_cofinal_fn (o : Ordinal.{u}) :
    ∃ f : o.cof.ord.ToType → o.ToType, IsCofinal (Set.range f) := by
  obtain ⟨S, hS, hcard⟩ := Order.exists_cof_eq o.ToType
  have he : #(o.cof.ord.ToType) = #S := by
    rw [Cardinal.mk_ord_toType, hcard, Ordinal.cof_toType]
  obtain ⟨e⟩ := Cardinal.eq.mp he
  let f := Subtype.val ∘ e
  refine ⟨f, fun x => ?_⟩
  obtain ⟨y, hyS, hxy⟩ := hS x
  obtain ⟨i, hi⟩ := e.surjective ⟨y, hyS⟩
  exact ⟨y, ⟨i, congrArg Subtype.val hi⟩, hxy⟩

private theorem rec_back_toType {b c : Cardinal.{u}} (e : b = c) (d : b.ord.ToType) :
    (e.symm ▸ (e ▸ d : c.ord.ToType) : b.ord.ToType) = d := by cases e; rfl

/-- The order-cofinality calculation below a normal measure: almost every index
is the initial ordinal of its cofinality. If the cofinality were regressive on
a measure-one set, normalize it to a constant; normalize every entry of cofinal
maps of that length; completeness then gives a single cofinal pattern for two
different indices, impossible. -/
theorem eventually_regular_initial_ord
    (hc : CompleteBelow U κ) (hn : PressingDown U)
    (hsing : ∀ i : (κ.ord.ToType), ({i} : Set (κ.ord.ToType)) ∉ (U : Filter (κ.ord.ToType))) :
    ∀ᶠ a in (U : Filter (κ.ord.ToType)), (ix a).cof.ord = ix a := by
  by_contra hbad
  have hne : ∀ᶠ a in (U : Filter (κ.ord.ToType)), (ix a).cof.ord ≠ ix a :=
    U.eventually_not.mpr hbad
  let reg (a : (κ.ord.ToType)) : (κ.ord.ToType) :=
    Ordinal.ToType.mk ⟨(ix a).cof.ord, (Ordinal.ord_cof_le _).trans_lt (ix_lt_bound a)⟩
  have hix (a : (κ.ord.ToType)) : ix (reg a) = (ix a).cof.ord := ix_mk _
  have hreg : ∀ᶠ a in (U : Filter (κ.ord.ToType)), reg a < a := by
    filter_upwards [hne] with a ha
    exact ix_lt_iff.mp ((hix a).trans_lt (lt_of_le_of_ne (Ordinal.ord_cof_le _) ha))
  obtain ⟨w, hw⟩ := hn reg hreg
  let c := (ix w).card
  have hcκ : c < κ := Cardinal.lt_ord.mp (ix_lt_bound w)
  have hcof : ∀ᶠ a in (U : Filter (κ.ord.ToType)), (ix a).cof = c := by
    filter_upwards [hw] with a ha
    have h := congrArg (fun a => (ix a).card) ha
    rwa [hix, Cardinal.card_ord] at h
  choose f hf using fun a : (κ.ord.ToType) => exists_cofinal_fn (ix a)
  let liftFn (a : (κ.ord.ToType)) (d : (ix a).cof.ord.ToType) : (κ.ord.ToType) :=
    Ordinal.ToType.mk ⟨(f a d).toOrd.1, (mem_Iio.mp (f a d).toOrd.2).trans (ix_lt_bound a)⟩
  have hLiftIx (a : (κ.ord.ToType)) (d : (ix a).cof.ord.ToType) : ix (liftFn a d) = (f a d).toOrd.1 := ix_mk _
  have hLiftLt (a : (κ.ord.ToType)) (d : (ix a).cof.ord.ToType) : liftFn a d < a :=
    ix_lt_iff.mp ((hLiftIx a d).trans_lt (mem_Iio.mp (f a d).toOrd.2))
  have hLiftCof {a b : (κ.ord.ToType)} (hba : b < a) : ∃ d, b ≤ liftFn a d := by
    let x : (ix a).ToType := Ordinal.ToType.mk ⟨ix b, ix_lt_iff.mpr hba⟩
    obtain ⟨y, ⟨d, rfl⟩, hxy⟩ := hf a x
    have hx : x.toOrd.1 = ix b := congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
    have hle : x.toOrd.1 ≤ (f a d).toOrd.1 := Ordinal.ToType.mk.symm.monotone hxy
    rw [hx, ← hLiftIx] at hle
    exact ⟨d, ix_le_iff.mp hle⟩
  let row (d : c.ord.ToType) (a : (κ.ord.ToType)) : (κ.ord.ToType) :=
    if he : (ix a).cof = c then liftFn a (he.symm ▸ d) else a
  have hrow (a : (κ.ord.ToType)) (he : (ix a).cof = c) (d : c.ord.ToType) :
      row d a = liftFn a (he.symm ▸ d) := by
    change (if h : (ix a).cof = c then liftFn a (h.symm ▸ d) else a) = _
    rw [dite_eq_left he]
  have hregRow (d : c.ord.ToType) : ∀ᶠ a in (U : Filter (κ.ord.ToType)), row d a < a := by
    filter_upwards [hcof] with a he
    rw [hrow a he]
    exact hLiftLt _ _
  choose value hv using fun d => hn (row d) (hregRow d)
  have hsmall : #(c.ord.ToType) < κ := by rwa [Cardinal.mk_ord_toType]
  have hcommon : ∀ᶠ a in (U : Filter (κ.ord.ToType)), ∀ d, row d a = value d := by
    have hh := hc c.ord.ToType hsmall (fun d => {a | row d a = value d}) hv
    exact mem_of_superset hh (fun _ h => mem_iInter.mp h)
  have hgood : ∀ᶠ a in (U : Filter (κ.ord.ToType)), (ix a).cof = c ∧ ∀ d, row d a = value d :=
    hcof.and hcommon
  have hpat (a : (κ.ord.ToType)) (h : (ix a).cof = c) :
      (∀ d, row d a < a) ∧ (∀ b < a, ∃ d, b ≤ row d a) := by
    refine ⟨fun d => (hrow a h d).symm ▸ hLiftLt a _, fun b hb => ?_⟩
    obtain ⟨d, hd⟩ := hLiftCof hb
    let d' : c.ord.ToType := h ▸ d
    refine ⟨d', ?_⟩
    rw [hrow a h d']
    change b ≤ liftFn a (h.symm ▸ (h ▸ d : c.ord.ToType))
    rwa [rec_back_toType h d]
  have heq (a b : (κ.ord.ToType))
      (ha : (ix a).cof = c ∧ ∀ d, row d a = value d)
      (hb : (ix b).cof = c ∧ ∀ d, row d b = value d) : a = b := by
    apply le_antisymm <;> by_contra! hlt
    · obtain ⟨d, hd⟩ := (hpat a ha.1).2 b hlt
      have hbd := (hpat b hb.1).1 d
      rw [ha.2 d] at hd
      rw [hb.2 d] at hbd
      exact (not_le_of_gt hbd) hd
    · obtain ⟨d, hd⟩ := (hpat b hb.1).2 a hlt
      have had := (hpat a ha.1).1 d
      rw [hb.2 d] at hd
      rw [ha.2 d] at had
      exact (not_le_of_gt had) hd
  obtain ⟨a, ha⟩ := Filter.nonempty_of_mem hgood
  apply hsing a
  exact mem_of_superset hgood (fun b hb => heq b a hb ha)

private theorem initial_of_cof_eq {a : κ.ord.ToType} (h : (ix a).cof.ord = ix a) :
    (ix a).card.ord = ix a := by
  have he := congrArg Ordinal.card h
  rw [Cardinal.card_ord] at he
  exact he ▸ h

/-- Ground strong-limitness and pressing down imply that the cardinal of almost every
initial segment is itself a strong pre-limit. -/
theorem eventually_strongPrelimit_card
    (hκ : IsStrongPrelimit κ) (ht : ContainsTails U) (hn : PressingDown U)
    (hinit : ∀ᶠ a in (U : Filter (κ.ord.ToType)), (ix a).cof.ord = ix a) :
    ∀ᶠ a in (U : Filter (κ.ord.ToType)), IsStrongPrelimit (ix a).card := by
  by_contra hbad
  have hb : ∀ᶠ a in (U : Filter (κ.ord.ToType)), ¬ IsStrongPrelimit (ix a).card :=
    U.eventually_not.mpr hbad
  let f (a : (κ.ord.ToType)) : (κ.ord.ToType) :=
    if h : ¬ IsStrongPrelimit (ix a).card then
      Ordinal.ToType.mk ⟨((not_isStrongPrelimit_iff.mp h).choose).ord,
        (Cardinal.ord_lt_ord.mpr (not_isStrongPrelimit_iff.mp h).choose_spec.1).trans_le
          (Cardinal.ord_card_le _)
          |>.trans (ix_lt_bound a)⟩
    else a
  have hf (a : (κ.ord.ToType)) (h : ¬ IsStrongPrelimit (ix a).card) :
      ix (f a) = (not_isStrongPrelimit_iff.mp h).choose.ord := by
    dsimp [f]
    rw [dite_eq_left h, ix_mk]
  have hreg : ∀ᶠ a in (U : Filter (κ.ord.ToType)), f a < a := by
    filter_upwards [hb] with a ha
    apply ix_lt_iff.mp
    rw [hf a ha]
    exact (Cardinal.ord_lt_ord.mpr (not_isStrongPrelimit_iff.mp ha).choose_spec.1).trans_le
      (Cardinal.ord_card_le _)
  obtain ⟨b, hconst⟩ := hn f hreg
  let c := (ix b).card
  have hcκ : c < κ := Cardinal.lt_ord.mp (ix_lt_bound b)
  have hpow : (2 : Cardinal) ^ c < κ := hκ hcκ
  let y : (κ.ord.ToType) := Ordinal.ToType.mk ⟨((2 : Cardinal.{u}) ^ c).ord, Cardinal.ord_lt_ord.mpr hpow⟩
  have hy : ix y = ((2 : Cardinal.{u}) ^ c).ord := ix_mk _
  have hh : ∀ᶠ a in (U : Filter (κ.ord.ToType)), False := by
    filter_upwards [hb, hconst, ht y, hinit] with a ha hab hya hia
    have he := congrArg (fun i : (κ.ord.ToType) => (ix i).card) hab
    rw [hf a ha, Cardinal.card_ord] at he
    have hu := (not_isStrongPrelimit_iff.mp ha).choose_spec.2
    rw [he] at hu
    have hx : (ix a).card ≤ (2 : Cardinal) ^ c := hu
    have ho : ((2 : Cardinal) ^ c).ord < ix a := by
      rw [← hy]
      exact ix_lt_iff.mpr hya
    rw [← initial_of_cof_eq hia] at ho
    have hlt : (2 : Cardinal) ^ c < (ix a).card := Cardinal.ord_lt_ord.mp ho
    exact (not_lt_of_ge hx) hlt
  exact hh.exists.choose_spec

/-- Almost every ordinal below an uncountable normal measure is the initial
ordinal of an inaccessible cardinal. -/
theorem inaccessibleStages_mem (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
    (hsing : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (hn : PressingDown U) : inaccessibleStages κ ∈ (U : Filter κ.ord.ToType) := by
  have ht := containsTails_of_completeBelow hκ.le U hc hsing
  have hκI := inaccessible_of_complete_nonprincipal U hκ hc hsing
  have hr := eventually_regular_initial_ord U hc hn hsing
  have hs := eventually_strongPrelimit_card U hκI.isStrongPrelimit ht hn hr
  let w : κ.ord.ToType := Ordinal.ToType.mk ⟨(ℵ₀ : Cardinal.{u}).ord, Cardinal.ord_lt_ord.mpr hκ⟩
  have hw : ix w = (ℵ₀ : Cardinal.{u}).ord := ix_mk _
  have hunc : ∀ᶠ a in (U : Filter κ.ord.ToType), ℵ₀ < (ix a).card :=
    ((ht w).and hr).mono (fun a hwa => by
      have ho : (ℵ₀ : Cardinal.{u}).ord < (ix a).card.ord := by
        rw [initial_of_cof_eq hwa.2, ← hw]
        exact ix_lt_iff.mpr hwa.1
      exact Cardinal.ord_lt_ord.mp ho)
  filter_upwards [hr, hs, hunc] with a hreg hs' ha
  let c := (ix a).card
  have hcof : (ix a).cof = c := by
    have he := congrArg Ordinal.card hreg
    rwa [Cardinal.card_ord] at he
  have he : c.ord = ix a := hcof ▸ hreg
  refine ⟨c, ⟨ha, ?_, hs'⟩, he.symm⟩
  exact he.symm ▸ hcof.ge

/-- A standard ground normal measure makes κ Mahlo in the stationary-inaccessibles
sense. This is proved directly from completeness, pressing down and club membership. -/
theorem stationaryInaccessibleMahlo_of_normal_measure (hκ : ℵ₀ < κ)
    (hc : CompleteBelow U κ)
    (hsing : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (hn : PressingDown U) : StationaryInaccessibleMahlo κ := by
  have : Nonempty κ.ord.ToType := ⟨Ordinal.ToType.mk ⟨0,
    Cardinal.ord_pos.mpr (aleph0_pos.trans hκ)⟩⟩
  have : NoMaxOrder κ.ord.ToType := by
    refine ⟨fun a => ?_⟩
    have hb := (Cardinal.isSuccLimit_ord hκ.le).succ_lt (ix_lt_bound a)
    refine ⟨Ordinal.ToType.mk ⟨_, hb⟩, ix_lt_iff.mp ?_⟩
    rw [ix_mk]
    exact lt_succ _
  have ht := containsTails_of_completeBelow hκ.le U hc hsing
  refine ⟨inaccessible_of_complete_nonprincipal U hκ hc hsing, ?_⟩
  intro C hC
  exact Filter.nonempty_of_mem (Filter.inter_mem (inaccessibleStages_mem U hκ hc hsing hn)
    (club_mem_of_pressingDown U ht hn hC))

/-- The ground coordinate set in the Karagila–Yuan hybrid is unbounded directly
from a normal measure on κ. -/
theorem activeStages_unbounded_of_normal_measure (hκ : ℵ₀ < κ)
    (hc : CompleteBelow U κ)
    (hsing : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (hn : PressingDown U) : ∀ a < κ, ∃ c ∈ activeStages κ, a < c :=
  activeStages_unbounded_of_mahlo (stationaryInaccessibleMahlo_of_normal_measure U hκ hc hsing hn)

end MeasureOneInaccessibles

#print axioms KaragilaYuan.NormalMeasureMahlo.stationaryInaccessibleMahlo_of_normal_measure
#print axioms KaragilaYuan.NormalMeasureMahlo.activeStages_unbounded_of_normal_measure
#print axioms KaragilaYuan.NormalMeasureMahlo.eventually_regular_initial_ord
#print axioms KaragilaYuan.NormalMeasureMahlo.eventually_strongPrelimit_card
#print axioms KaragilaYuan.NormalMeasureMahlo.club_mem_of_pressingDown
#print axioms KaragilaYuan.NormalMeasureMahlo.inaccessible_of_complete_nonprincipal

end KaragilaYuan.NormalMeasureMahlo
