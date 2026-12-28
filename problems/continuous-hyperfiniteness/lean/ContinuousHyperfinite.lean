import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousOn
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum

/-!
Jackson--Kang, arXiv:2612.23502v1, Question 2.22.

We construct the actual Prüfer 2-group as the dyadic torsion subgroup
of ℚ/ℤ (Mathlib AddCircle). Its nested finite subgroups have the
generator property needed to construct finite G-clopen equivalence
relations on the full product shift Bool^G, including constant-one.
We use additive notation for the group; the shift is x(t-g).
-/

open Set Topology

namespace ContinuousHyperfinite

abbrev Circle := AddCircle (1 : ℚ)
local instance : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩

def circleH (n : ℕ) : AddSubgroup Circle where
  carrier := {x | (2 ^ n : ℕ) • x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (2 ^ n : ℕ) • (a + b) = 0
    rw [nsmul_add, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    change (2 ^ n : ℕ) • (-a) = 0
    rw [smul_neg, ha, neg_zero]

@[simp] theorem mem_circleH {n : ℕ} {x : Circle} :
    x ∈ circleH n ↔ (2 ^ n : ℕ) • x = 0 := Iff.rfl

theorem circleH_mono : Monotone circleH := by
  intro n m hnm x hx
  rw [mem_circleH, ← addOrderOf_dvd_iff_nsmul_eq_zero] at hx ⊢
  exact hx.trans (pow_dvd_pow 2 hnm)

theorem circleH_finite (n : ℕ) : (circleH n : Set Circle).Finite :=
  AddCircle.finite_torsion (1 : ℚ) (pow_pos (by norm_num : 0 < (2 : ℕ)) n)

def dyadicGroup : AddSubgroup Circle where
  carrier := {x | ∃ n : ℕ, x ∈ circleH n}
  zero_mem' := ⟨0, (circleH 0).zero_mem⟩
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, (circleH (max n m)).add_mem
      (circleH_mono (le_max_left _ _) hn) (circleH_mono (le_max_right _ _) hm)⟩
  neg_mem' := by
    rintro a ⟨n, hn⟩
    exact ⟨n, (circleH n).neg_mem hn⟩

abbrev G := ↥dyadicGroup

def H (n : ℕ) : AddSubgroup G := (circleH n).comap dyadicGroup.subtype

@[simp] theorem mem_H {n : ℕ} {g : G} : g ∈ H n ↔ g.val ∈ circleH n :=
  Iff.rfl

theorem H_mono : Monotone H := by
  intro n m hnm g hg
  exact circleH_mono hnm hg

theorem H_finite (n : ℕ) : (H n : Set G).Finite := by
  exact (circleH_finite n).preimage (fun a b _ _ h => Subtype.ext h)

theorem H_exhaust (g : G) : ∃ n : ℕ, g ∈ H n := g.property

theorem G_countable : Countable G := by
  have he : (dyadicGroup : Set Circle) = ⋃ n : ℕ, (circleH n : Set Circle) := by
    ext g
    exact mem_iUnion.symm
  apply Set.Countable.to_subtype
  rw [he]
  exact Set.countable_iUnion (fun n => (circleH_finite n).countable)

/-- Explicit elements of successively larger order, proving the
group is genuinely infinite, rather than merely a tower of groups. -/
noncomputable def generator (n : ℕ) : G :=
  ⟨((1 : ℚ) / (↑(2 ^ n : ℕ) : ℚ) : Circle), by
    refine ⟨n, ?_⟩
    apply mem_circleH.mpr
    have ho : addOrderOf ((1 : ℚ) / (↑(2 ^ n : ℕ) : ℚ) : Circle) = 2 ^ n :=
      AddCircle.addOrderOf_period_div (pow_pos (by norm_num : 0 < (2 : ℕ)) n)
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, ho]⟩

theorem generator_order (n : ℕ) : addOrderOf (generator n).val = 2 ^ n := by
  change addOrderOf ((1 : ℚ) / (↑(2 ^ n : ℕ) : ℚ) : Circle) = 2 ^ n
  exact AddCircle.addOrderOf_period_div (pow_pos (by norm_num : 0 < (2 : ℕ)) n)

theorem G_infinite : Infinite G :=
  Infinite.of_injective generator (fun n m h =>
    Nat.pow_right_injective (by norm_num : 2 ≤ (2 : ℕ)) (by
      simpa only [generator_order] using congrArg (fun x : G => addOrderOf x.val) h))

theorem exact_circle_order {n : ℕ} {g : Circle}
    (hg : g ∈ circleH (n + 1)) (hn : g ∉ circleH n) :
    addOrderOf g = 2 ^ (n + 1) := by
  have hd : addOrderOf g ∣ 2 ^ (n + 1) :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (mem_circleH.mp hg)
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hj' : j = n + 1 := by
    by_contra hne
    have hle : j ≤ n := by omega
    have hgj : g ∈ circleH j := by
      apply mem_circleH.mpr
      rw [← he]
      exact addOrderOf_nsmul_eq_zero _
    exact hn (circleH_mono hle hgj)
  simpa only [hj'] using he

/-- An element entering the next subgroup generates that entire
subgroup. We check this inside ℚ/ℤ by the torsion cardinal bound and
the distinct nsmul multiples up to its exact order. -/
theorem circleH_generated {n : ℕ} {g : Circle}
    (hg : g ∈ circleH (n + 1)) (hn : g ∉ circleH n) :
    circleH (n + 1) = AddSubgroup.zmultiples g := by
  have ho := exact_circle_order hg hn
  have hsub : AddSubgroup.zmultiples g ≤ circleH (n + 1) :=
    AddSubgroup.zmultiples_le.mpr hg
  let f : Fin (2 ^ (n + 1)) → ↥(AddSubgroup.zmultiples g) := fun i =>
    ⟨i.val • g, (AddSubgroup.zmultiples g).nsmul_mem
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul g⟩) i.val⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Fin.ext
    apply nsmul_injOn_Iio_addOrderOf (x := g)
    · rw [mem_Iio, ho]
      exact a.isLt
    · rw [mem_Iio, ho]
      exact b.isLt
    · exact congrArg Subtype.val he
  have hcard : (↑(2 ^ (n + 1) : ℕ) : ℕ∞) ≤
      (AddSubgroup.zmultiples g : Set Circle).encard := by
    change (↑(2 ^ (n + 1) : ℕ) : ℕ∞) ≤ ENat.card ↥(AddSubgroup.zmultiples g)
    simpa using ENat.card_le_card_of_injective (f := f) hf
  have hcard' : (circleH (n + 1) : Set Circle).encard ≤ (↑(2 ^ (n + 1) : ℕ) : ℕ∞) :=
    AddCircle.card_torsion_le_of_isSMulRegular (1 : ℚ) (2 ^ (n + 1))
      (pow_ne_zero _ (by norm_num)) <| IsSMulRegular.of_right_eq_zero_of_smul
      (fun _ hx => by simpa [nsmul_eq_mul, pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)] using hx)
  have hs : (AddSubgroup.zmultiples g : Set Circle) = circleH (n + 1) :=
    (circleH_finite (n + 1)).eq_of_subset_of_encard_le' hsub (hcard'.trans hcard)
  ext x
  exact Set.ext_iff.mp hs.symm x

theorem H_generated {n : ℕ} {g : G} (hg : g ∈ H (n + 1)) (hn : g ∉ H n) :
    H (n + 1) ≤ AddSubgroup.zmultiples g := by
  intro x hx
  have he := circleH_generated (mem_H.mp hg) (fun h => hn (mem_H.mpr h) : g.val ∉ circleH n)
  have hx' : x.val ∈ AddSubgroup.zmultiples g.val := by
    rw [← he]
    exact mem_H.mp hx
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hx'
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, Subtype.ext hm⟩

/-- Full shift with the usual product topology of the discrete
two-point space, not a finer topology. -/
abbrev Config := G → Bool

def shift (g : G) (x : Config) : Config := fun t => x (t - g)

@[simp] theorem shift_zero (x : Config) : shift 0 x = x := by
  funext t
  simp [shift]

theorem shift_comp (g h : G) (x : Config) :
    shift g (shift h x) = shift (g + h) x := by
  funext t
  simp [shift, sub_sub]

theorem shift_continuous (g : G) : Continuous (shift g) :=
  continuous_pi (fun (a : G) => continuous_apply (a - g))

def GlobalConst (x : Config) : Prop := ∀ g, x g = x 0

theorem shift_of_const (x : Config) (hc : GlobalConst x) (g : G) :
    shift g x = x := by
  funext t
  exact (hc (t - g)).trans (hc t).symm

def ConstOn (n : ℕ) (x : Config) : Prop := ∀ g ∈ H n, x g = x 0

theorem constOn_mono {n m : ℕ} {x : Config} (hnm : n ≤ m) (hc : ConstOn m x) :
    ConstOn n x := fun g hg => hc g (H_mono hnm hg)

theorem constOn_shift {n : ℕ} {x : Config} {g : G}
    (hg : g ∈ H n) (hc : ConstOn n x) : ConstOn n (shift g x) := by
  intro t ht
  change x (t - g) = x (0 - g)
  exact (hc _ ((H n).sub_mem ht hg)).trans
    (hc _ ((H n).sub_mem (H n).zero_mem hg)).symm

theorem constOn_shift_iff {n : ℕ} {x : Config} {g : G} (hg : g ∈ H n) :
    ConstOn n (shift g x) ↔ ConstOn n x := by
  refine ⟨?_, constOn_shift hg⟩
  intro hc
  have hh := constOn_shift ((H n).neg_mem hg) hc
  rw [shift_comp, neg_add_cancel, shift_zero] at hh
  exact hh

/-- n is the first index strictly above k where x ceases to be
constant on the finite subgroup. -/
def Exit (k : ℕ) (x : Config) (n : ℕ) : Prop :=
  k < n ∧ ¬ ConstOn n x ∧ ∀ j, k < j → j < n → ConstOn j x

theorem exit_exists {k : ℕ} {x : Config} (hx : ¬ GlobalConst x) :
    ∃ n, Exit k x n := by
  classical
  have he : ∃ n : ℕ, k < n ∧ ¬ ConstOn n x := by
    obtain ⟨g, hg⟩ := not_forall.mp hx
    obtain ⟨j, hj⟩ := H_exhaust g
    refine ⟨max (k + 1) j, (Nat.lt_succ_self k).trans_le (le_max_left _ _), ?_⟩
    intro h
    exact hg (h g (H_mono (le_max_right _ _) hj))
  refine ⟨Nat.find he, (Nat.find_spec he).1, (Nat.find_spec he).2, ?_⟩
  intro j hj hlt
  by_contra hnc
  exact Nat.find_min he hlt ⟨hj, hnc⟩

theorem exit_unique {k : ℕ} {x : Config} {n m : ℕ}
    (hn : Exit k x n) (hm : Exit k x m) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim (hn.2.1 (hm.2.2 n hn.1 h))
  · exact h
  · exact False.elim (hm.2.1 (hn.2.2 m hm.1 h))

theorem exit_shift {k n : ℕ} {x : Config} {g : G}
    (hn : Exit k x n) (hg : g ∈ H (n - 1)) :
    Exit k (shift g x) n := by
  refine ⟨hn.1, ?_, ?_⟩
  · exact fun hc => hn.2.1 ((constOn_shift_iff (H_mono (Nat.sub_le _ _) hg)).mp hc)
  · intro j hj hjn
    have hp : k < n - 1 := by omega
    have hlt : n - 1 < n := by omega
    have hc := constOn_shift hg (hn.2.2 (n - 1) hp hlt)
    exact constOn_mono (by omega) hc

/-- The finite equivalence at stage k. Constant configurations have
singleton classes. Otherwise the class is the H_(n-1) orbit at the
first exit n>k. -/
def E (k : ℕ) (x y : Config) : Prop :=
  x = y ∨ ∃ n : ℕ, ∃ g : G, Exit k x n ∧ g ∈ H (n - 1) ∧ y = shift g x

theorem E_equivalence (k : ℕ) : Equivalence (E k) := by
  constructor
  · exact fun x => Or.inl rfl
  · intro x y h
    rcases h with e | ⟨n, g, hn, hg, e⟩
    · exact Or.inl e.symm
    · subst y
      refine Or.inr ⟨n, -g, exit_shift hn hg, (H (n - 1)).neg_mem hg, ?_⟩
      rw [shift_comp, neg_add_cancel, shift_zero]
  · intro x y z hxy hyz
    rcases hxy with h | ⟨n, g, hn, hg, h⟩
    · subst y
      exact hyz
    · subst y
      rcases hyz with h | ⟨m, h, hm, hh, e⟩
      · subst z
        exact Or.inr ⟨n, g, hn, hg, rfl⟩
      · have he := exit_unique (exit_shift hn hg) hm
        subst m
        refine Or.inr ⟨n, h + g, hn, (H (n - 1)).add_mem hh hg, ?_⟩
        exact e.trans (shift_comp h g x)

theorem E_finite (k : ℕ) (x : Config) : {y | E k x y}.Finite := by
  classical
  by_cases he : ∃ n, Exit k x n
  · obtain ⟨n, hn⟩ := he
    apply ((H_finite (n - 1)).image (fun g => shift g x)).subset
    intro y hy
    rcases hy with h | ⟨m, g, hm, hg, heq⟩
    · exact ⟨0, (H (n - 1)).zero_mem, (shift_zero x).trans h⟩
    · have hnm := exit_unique hn hm
      subst m
      exact ⟨g, hg, heq.symm⟩
  · apply (Set.finite_singleton x).subset
    intro y hy
    rcases hy with h | ⟨n, _, hn, _, _⟩
    · exact h.symm
    · exact False.elim (he ⟨n, hn⟩)

def Orbit (x y : Config) : Prop := ∃ g : G, y = shift g x

theorem E_suborbit {k : ℕ} {x y : Config} (h : E k x y) : Orbit x y := by
  rcases h with e | ⟨_, g, _, _, he⟩
  · exact ⟨0, e.symm.trans (shift_zero x).symm⟩
  · exact ⟨g, he⟩

theorem E_contains_H {k : ℕ} {g : G} (hg : g ∈ H k) (x : Config) :
    E k x (shift g x) := by
  classical
  by_cases hc : GlobalConst x
  · exact Or.inl (shift_of_const x hc g).symm
  · obtain ⟨n, hn⟩ := exit_exists (k := k) hc
    exact Or.inr ⟨n, g, hn, H_mono (by have := hn.1; omega) hg, rfl⟩

theorem E_mono {k l : ℕ} (hkl : k ≤ l) : ∀ x y, E k x y → E l x y := by
  intro x y h
  rcases h with e | ⟨n, g, hn, hg, e⟩
  · exact Or.inl e
  · have hnc : ¬ GlobalConst x := fun hc => hn.2.1 (fun a _ => hc a)
    obtain ⟨m, hm⟩ := exit_exists (k := l) hnc
    have hnm : n ≤ m := by
      by_contra h
      have hlt : m < n := lt_of_not_ge h
      exact hm.2.1 (hn.2.2 m (hkl.trans_lt hm.1) hlt)
    exact Or.inr ⟨m, g, hm, H_mono (by omega) hg, e⟩

theorem E_exhausts_orbit (x y : Config) :
    (∃ k : ℕ, E k x y) ↔ Orbit x y := by
  constructor
  · rintro ⟨_, h⟩
    exact E_suborbit h
  · rintro ⟨g, rfl⟩
    obtain ⟨k, hk⟩ := H_exhaust g
    exact ⟨k, E_contains_H hk x⟩

/-- The actual shift stabilizer. Equality of shifted configurations
is handled through this subgroup; it is not inferred from freeness
(which is false on the full shift). -/
def stab (x : Config) : AddSubgroup G where
  carrier := {g | shift g x = x}
  zero_mem' := shift_zero x
  add_mem' := by
    intro a b ha hb
    change shift a x = x at ha
    change shift b x = x at hb
    change shift (a + b) x = x
    rw [← shift_comp, hb, ha]
  neg_mem' := by
    intro a ha
    change shift a x = x at ha
    change shift (-a) x = x
    have he := congrArg (shift (-a)) ha
    rw [shift_comp, neg_add_cancel, shift_zero] at he
    exact he.symm

theorem collision_stab {g h : G} {x : Config} (he : shift g x = shift h x) :
    g - h ∈ stab x := by
  change shift (g - h) x = x
  have hw := congrArg (shift (-h)) he
  rw [shift_comp, shift_comp, neg_add_cancel, shift_zero] at hw
  simpa [sub_eq_add_neg, add_comm] using hw

theorem constOn_of_stab_le {j : ℕ} {x : Config} (hs : H j ≤ stab x) :
    ConstOn j x := by
  intro a ha
  have he : shift a x = x := hs ha
  have hw := congrFun he a
  simpa [shift] using hw.symm

theorem constOn_of_exact_stab {j : ℕ} {x : Config} {g : G}
    (hg : g ∈ H (j + 1)) (hprev : g ∉ H j) (hs : g ∈ stab x) :
    ConstOn (j + 1) x :=
  constOn_of_stab_le ((H_generated hg hprev).trans (AddSubgroup.zmultiples_le.mpr hs))

/-- The crucial clopen slice formula. If the exact level of g is
j+1>k, its E_k section is precisely the configurations constant on
H_(j+1). The proof handles arbitrary stabilizers. -/
theorem section_exact {j k : ℕ} {x : Config} {g : G}
    (hk : k < j + 1) (hg : g ∈ H (j + 1)) (hprev : g ∉ H j) :
    E k x (shift g x) ↔ ConstOn (j + 1) x := by
  constructor
  · intro h
    rcases h with he | ⟨n, a, hn, ha, he⟩
    · exact constOn_of_exact_stab hg hprev he.symm
    · by_cases hlt : j + 1 < n
      · exact hn.2.2 (j + 1) hk hlt
      · have hle : n ≤ j + 1 := le_of_not_gt hlt
        have ha' : a ∈ H j := H_mono (by omega) ha
        have hsub : g - a ∈ H (j + 1) :=
          (H (j + 1)).sub_mem hg (H_mono (Nat.le_succ j) ha')
        have hnot : g - a ∉ H j := by
          intro hh
          apply hprev
          have hw := (H j).add_mem hh ha'
          simpa only [sub_add_cancel] using hw
        exact constOn_of_exact_stab hsub hnot (collision_stab he)
  · intro hc
    classical
    by_cases hglobal : GlobalConst x
    · exact Or.inl (shift_of_const x hglobal g).symm
    · obtain ⟨n, hn⟩ := exit_exists (k := k) hglobal
      have hlt : j + 1 < n := by
        by_contra h
        exact hn.2.1 (constOn_mono (le_of_not_gt h) hc)
      exact Or.inr ⟨n, g, hn, H_mono (by omega) hg, rfl⟩

theorem ConstOn_clopen (n : ℕ) : IsClopen {x : Config | ConstOn n x} := by
  have he : {x : Config | ConstOn n x} =
      ⋂ a ∈ (H n : Set G), {x : Config | x a = x 0} := by
    ext x
    simp [ConstOn]
  rw [he]
  apply (H_finite n).isClopen_biInter
  intro a _
  change IsClopen ((fun x : Config => (x a, x 0)) ⁻¹' {z : Bool × Bool | z.1 = z.2})
  exact (isClopen_discrete _).preimage
    ((continuous_apply a).prodMk (continuous_apply (0 : G)))

theorem E_clopen (k : ℕ) (g : G) : IsClopen {x : Config | E k x (shift g x)} := by
  classical
  let j := Nat.find (H_exhaust g)
  have hg : g ∈ H j := Nat.find_spec (H_exhaust g)
  by_cases hjk : j ≤ k
  · have he : {x : Config | E k x (shift g x)} = univ :=
      Set.eq_univ_of_forall (fun x => E_contains_H (H_mono hjk hg) x)
    rw [he]
    exact isClopen_univ
  · have hkj : k < j := lt_of_not_ge hjk
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hprev : g ∉ H l := Nat.find_min (H_exhaust g) (by
      change l < j
      rw [hl]
      exact Nat.lt_succ_self l)
    have hg' : g ∈ H (l + 1) := by simpa only [hl] using hg
    have hk' : k < l + 1 := by simpa only [hl] using hkj
    have he : {x : Config | E k x (shift g x)} =
        {x : Config | ConstOn (l + 1) x} := by
      ext x
      exact section_exact hk' hg' hprev
    rw [he]
    exact ConstOn_clopen _

/-- The shift action is continuous when the indexing group is given
the discrete topology as in the question. -/
theorem shift_joint_discrete :
    letI : TopologicalSpace G := ⊥
    Continuous (fun gx : G × Config => shift gx.1 gx.2) := by
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  exact continuous_prod_of_discrete_left.mpr shift_continuous

/-- The exact counterexample to the strengthened Theorem 2.20
requested in Question 2.22: a countably infinite group and a finite
G-clopen equivalence relation on the full shift with constant-one in
its field. The relation here is even contained in the orbit relation. -/
theorem question_2_22_counterexample :
    Countable G ∧ Infinite G ∧
      ∃ R : Config → Config → Prop,
        Equivalence R ∧ (∀ x, {y | R x y}.Finite) ∧
        (∀ g : G, IsClopen {x : Config | R x (shift g x)}) ∧
        (∀ x y, R x y → Orbit x y) ∧ R (fun _ => true) (fun _ => true) :=
  ⟨G_countable, G_infinite, E 0, E_equivalence 0, E_finite 0, E_clopen 0,
    fun _ _ h => E_suborbit h, Or.inl rfl⟩

/-- The stronger result: the entire orbit equivalence relation is
continuously G-hyperfinite in Definition 2.6(1), via E_k. -/
theorem continuously_hyperfinite_prufer_shift :
    ∃ R : ℕ → Config → Config → Prop,
      (∀ k, Equivalence (R k)) ∧ (∀ k x, {y | R k x y}.Finite) ∧
      (∀ k (g : G), IsClopen {x : Config | R k x (shift g x)}) ∧
      (∀ k l, k ≤ l → ∀ x y, R k x y → R l x y) ∧
      ∀ x y, (∃ k, R k x y) ↔ Orbit x y :=
  ⟨E, E_equivalence, E_finite, E_clopen, fun _ _ h => E_mono h, E_exhausts_orbit⟩

#print axioms question_2_22_counterexample
#print axioms continuously_hyperfinite_prufer_shift
#print axioms shift_joint_discrete
#print axioms circleH_generated

end ContinuousHyperfinite
