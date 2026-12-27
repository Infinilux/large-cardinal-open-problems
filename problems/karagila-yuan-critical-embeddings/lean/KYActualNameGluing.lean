import KYForcingNames
import Mathlib.Data.Set.Lattice.Image

/-! Apply the uniform-support gluing construction to actual forcing names. -/

namespace KYForcingNames.Name

open scoped Classical

universe u

variable {P G : Type u} [Preorder P] [Group G] [MulAction G P]

/-- Translation by an order automorphism commutes with name restriction. -/
theorem smul_restrict (g : G) (x : Name P) (p : P)
    (ord : ∀ r s : P, g • r ≤ g • s ↔ r ≤ s) :
    g • restrict x p = restrict (g • x) (g • p) := by
  apply eq_iff_entries.mpr
  rw [entries_smul]
  ext ⟨q, y⟩
  constructor
  · rintro ⟨⟨r, b⟩, hr, h⟩
    obtain ⟨s, hs, hrs, hrp⟩ := mem_entries_restrict.mp hr
    cases h
    exact mem_entries_restrict.mpr
      ⟨g • s, entries_smul g x ▸ ⟨(s, b), hs, rfl⟩, (ord r s).2 hrs, (ord r p).2 hrp⟩
  · intro h
    obtain ⟨r, hr, hqr, hqp⟩ := mem_entries_restrict.mp h
    rw [entries_smul] at hr
    obtain ⟨⟨s, b⟩, hs, hsb⟩ := hr
    have hsr : g • s = r := congrArg Prod.fst hsb
    have hby : g • b = y := congrArg Prod.snd hsb
    have hq : g • (g⁻¹ • q) = q := smul_inv_smul g q
    have hqs : g⁻¹ • q ≤ s :=
      (ord _ _).mp (by simpa only [hq, hsr] using hqr)
    have hq' : g⁻¹ • q ≤ p :=
      (ord _ _).mp (by simpa only [hq] using hqp)
    exact ⟨(g⁻¹ • q, b), mem_entries_restrict.mpr ⟨s, hs, hqs, hq'⟩, Prod.ext hq hby⟩

/-- Glue the orbit of the restriction below p over subgroup H. -/
noncomputable def glue (H : Subgroup G) (x : Name P) (p : P) : Name P :=
  ofEntries (⋃ h : H, entries ((h : G) • restrict x p))

@[simp] theorem entries_glue (H : Subgroup G) (x : Name P) (p : P) :
    entries (glue H x p) = ⋃ h : H, entries ((h : G) • restrict x p) :=
  entries_ofEntries _

/-- By construction the same subgroup fixes the orbit-union name exactly. -/
theorem smul_glue (H : Subgroup G) (g : H) (x : Name P) (p : P) :
    (g : G) • glue H x p = glue H x p := by
  apply eq_iff_entries.mpr
  rw [entries_smul, entries_glue]
  ext a
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb
    apply Set.mem_iUnion.mpr
    refine ⟨g * k, ?_⟩
    rw [Subgroup.coe_mul, mul_smul, entries_smul]
    exact ⟨b, hk, h⟩
  · intro ha
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
    have h : ((g * (g⁻¹ * k) : H) : G) • restrict x p = (k : G) • restrict x p := by simp
    rw [← h, Subgroup.coe_mul, mul_smul, entries_smul] at hk
    obtain ⟨b, hb, hab⟩ := hk
    exact ⟨b, Set.mem_iUnion.mpr ⟨g⁻¹ * k, hb⟩, hab⟩

/-- If atomic root conditions are restricted, hereditary symmetry of the
children is unchanged; the new root may need a different support. -/
theorem child_restrict {p : P} {x y : Name P} (h : Child y (restrict x p)) :
    Child y x := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨r, hr, _, _⟩ := mem_entries_restrict.mp hq
  exact ⟨r, hr⟩

/-- Gluing hereditarily symmetric inputs along an allowed subgroup yields
an actual hereditarily symmetric name. -/
theorem hs_glue (S : Set (Subgroup G))
    (up : ∀ K ∈ S, ∀ L : Subgroup G, K ≤ L → L ∈ S)
    (normal : ∀ K ∈ S, ∀ g : G, K.map (MulAut.conj g).toMonoidHom ∈ S)
    (H : Subgroup G) (hH : H ∈ S) (x : Name P) (hx : HS S x) (p : P) :
    HS S (glue H x p) := by
  refine (hs_iff S _).mpr ⟨up H hH _ ?_, ?_⟩
  · intro g hg
    exact smul_glue H ⟨g, hg⟩ x p
  · rintro y ⟨q, hq⟩
    rw [entries_glue] at hq
    obtain ⟨h, hh⟩ := Set.mem_iUnion.mp hq
    rw [entries_smul] at hh
    obtain ⟨⟨r, z⟩, hz, heq⟩ := hh
    have he : (h : G) • z = y := congrArg Prod.snd heq
    have hzx := child_restrict (show Child z (restrict x p) from ⟨r, hz⟩)
    rw [← he]
    exact hs_smul_of_normal S normal _ _ (((hs_iff S x).mp hx).2 z hzx)

theorem mem_val_glue_iff (H : Subgroup G) (F : Set P) (x : Name P) (p : P) (a : ZFSet.{u}) :
    a ∈ val F (glue H x p) ↔ ∃ h : H, a ∈ val F ((h : G) • restrict x p) := by
  constructor
  · intro ha
    obtain ⟨q, hq, y, hy, hv⟩ := (mem_val_iff F _ a).mp ha
    rw [entries_glue] at hy
    obtain ⟨h, hh⟩ := Set.mem_iUnion.mp hy
    exact ⟨h, (mem_val_iff F _ a).mpr ⟨q, hq, y, hh, hv⟩⟩
  · rintro ⟨h, ha⟩
    obtain ⟨q, hq, y, hy, hv⟩ := (mem_val_iff F _ a).mp ha
    exact (mem_val_iff F _ a).mpr ⟨q, hq, y, entries_glue H x p ▸ Set.mem_iUnion.mpr ⟨h, hy⟩, hv⟩

/-- With the branch-agreement hypothesis, the genuine glued name has the
expected value. Branch agreement is not asserted from symmetry alone. -/
theorem val_glue_of_active (H : Subgroup G) (F : Set P) (x : Name P) (p : P)
    (hp : p ∈ F) (v : ZFSet.{u})
    (up : ∀ {q r}, q ∈ F → q ≤ r → r ∈ F)
    (dir : ∀ {q r}, q ∈ F → r ∈ F → ∃ s ∈ F, s ≤ q ∧ s ≤ r)
    (ord : ∀ (h : H) (q r : P), (h : G) • q ≤ (h : G) • r ↔ q ≤ r)
    (active : ∀ h : H, (h : G) • p ∈ F → val F ((h : G) • x) = v) :
    val F (glue H x p) = v := by
  apply ZFSet.ext
  intro a
  rw [mem_val_glue_iff]
  constructor
  · rintro ⟨h, hh⟩
    rw [smul_restrict _ _ _ (ord h), val_restrict F _ _ up dir] at hh
    by_cases ht : (h : G) • p ∈ F
    · rwa [ite_eq_left ht, active h ht] at hh
    · rw [ite_eq_right ht] at hh
      exact (ZFSet.notMem_empty _ hh).elim
  · intro ha
    refine ⟨1, ?_⟩
    have ht : ((1 : H) : G) • p ∈ F := by simpa using hp
    rw [smul_restrict _ _ _ (ord 1), val_restrict F _ _ up dir, ite_eq_left ht, active 1 ht]
    exact ha

#print axioms smul_restrict
#print axioms smul_glue
#print axioms hs_glue
#print axioms val_glue_of_active

end KYForcingNames.Name
