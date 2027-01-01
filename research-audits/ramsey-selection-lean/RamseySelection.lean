module
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases

@[expose] public section
open scoped Pointwise BigOperators
open Finset

namespace RamseySelection

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {G : Type*} [Group G] [MulAction G α]

/-- 小集合上延拓为恒等的选择器；在大集合上恰选 n 点。 -/
structure hs_Selector (n : ℕ) where
  val : Finset α → Finset α
  sub : ∀ D, val D ⊆ D
  card : ∀ D, (val D).card = min n D.card

def hs_inv (G : Type*) [Group G] [MulAction G α] (D S : Finset α) : Prop :=
  ∀ g : G, g • D = D → g • S = S

/-- 集合 D 的稳定子在 x 上的实际轨道。 -/
noncomputable def hs_orb (G : Type*) [Group G] [MulAction G α]
    (D : Finset α) (x : α) : Finset α := by
  classical
  exact univ.filter (fun y => ∃ g : G, g • D = D ∧ g • x = y)

theorem hs_mem_orb {D : Finset α} {x y : α} :
    y ∈ hs_orb G D x ↔ ∃ g : G, g • D = D ∧ g • x = y := by
  classical
  simp [hs_orb]

theorem hs_orb_sub {D : Finset α} {x : α} (h : x ∈ D) :
    hs_orb G D x ⊆ D := by
  intro y hy
  obtain ⟨g,hg,rfl⟩ := hs_mem_orb.mp hy
  rw [← hg]
  exact smul_mem_smul_finset h

theorem hs_orb_self (D : Finset α) (x : α) : x ∈ hs_orb G D x :=
  hs_mem_orb.mpr ⟨1, one_smul _ _, one_smul _ _⟩

theorem hs_orb_eq {D : Finset α} {x y : α} (h : y ∈ hs_orb G D x) :
    hs_orb G D y = hs_orb G D x := by
  obtain ⟨g,hg,rfl⟩ := hs_mem_orb.mp h
  ext z
  simp only [hs_mem_orb]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨k*g, by rw [mul_smul,hg,hk], mul_smul _ _ _⟩
  · rintro ⟨k,hk,rfl⟩
    have hgi : g⁻¹ • D = D := by
      calc g⁻¹ • D = g⁻¹ • (g • D) := congrArg (g⁻¹ • ·) hg.symm
           _ = D := inv_smul_smul _ _
    exact ⟨k*g⁻¹, by rw [mul_smul, hgi,hk],
      by rw [mul_smul, inv_smul_smul]⟩

theorem hs_orb_disj {D : Finset α} {x y : α}
    (h : hs_orb G D x ≠ hs_orb G D y) : Disjoint (hs_orb G D x) (hs_orb G D y) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  exact h ((hs_orb_eq hz).symm.trans (hs_orb_eq hz'))

theorem hs_orb_inv {D : Finset α} (x : α) : hs_inv G D (hs_orb G D x) := by
  intro g hg
  apply eq_of_subset_of_card_le ?_ (by rw [Finset.card_smul_finset])
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_smul_finset.mp hy
  obtain ⟨k,hk,rfl⟩ := hs_mem_orb.mp hz
  exact hs_mem_orb.mpr ⟨g*k, by rw [mul_smul,hk,hg], mul_smul _ _ _⟩

noncomputable def hs_orbs (G : Type*) [Group G] [MulAction G α] (D : Finset α) :
    Finset (Finset α) := D.image (hs_orb G D)

/-- 稳定子不变的 n 点集等价于轨道的一个子族，其大小之和为 n。 -/
theorem hs_orbit_sum (D : Finset α) (n : ℕ) :
    (∃ S ⊆ D, S.card = n ∧ hs_inv G D S) ↔
    ∃ T ⊆ hs_orbs G D, ∑ O ∈ T, O.card = n := by
  have disj {T : Finset (Finset α)} (hT : T ⊆ hs_orbs G D) :
      (T : Set (Finset α)).PairwiseDisjoint id := by
    intro X hX Y hY hXY
    obtain ⟨x,-,rfl⟩ := mem_image.mp (hT hX)
    obtain ⟨y,-,rfl⟩ := mem_image.mp (hT hY)
    exact hs_orb_disj hXY
  constructor
  · rintro ⟨S,hS,hn,hi⟩
    let T := S.image (hs_orb G D)
    have hT : T ⊆ hs_orbs G D := image_subset_image hS
    have hU : T.biUnion id = S := by
      ext y
      simp only [mem_biUnion, T, mem_image, id_eq]
      constructor
      · rintro ⟨_,⟨x,hx,rfl⟩,hy⟩
        obtain ⟨g,hg,rfl⟩ := hs_mem_orb.mp hy
        rw [← hi g hg]
        exact smul_mem_smul_finset hx
      · intro hy
        exact ⟨hs_orb G D y,⟨y,hy,rfl⟩,hs_orb_self D y⟩
    exact ⟨T,hT,by simpa using (card_biUnion (disj hT)).symm.trans (congrArg Finset.card hU |>.trans hn)⟩
  · rintro ⟨T,hT,hn⟩
    refine ⟨T.biUnion id, ?_, card_biUnion (disj hT) |>.trans hn, ?_⟩
    · intro y hy
      obtain ⟨O,hO,hy⟩ := mem_biUnion.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hT hO)
      exact hs_orb_sub hx hy
    · intro g hg
      apply eq_of_subset_of_card_le ?_ (by rw [Finset.card_smul_finset])
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_smul_finset.mp hy
      obtain ⟨O,hO,hz⟩ := mem_biUnion.mp hz
      obtain ⟨x,-,rfl⟩ := mem_image.mp (hT hO)
      refine mem_biUnion.mpr ⟨hs_orb G D x,hO,?_⟩
      change g • z ∈ hs_orb G D x
      rw [← hs_orb_inv x g hg]
      exact smul_mem_smul_finset hz

omit [Fintype α] in
/-- 纸面构造：在每个集合轨道中选代表，再由群作用传递选集。 -/
theorem hs_equivariant (n : ℕ)
    (h : ∀ D : Finset α, n < D.card → ∃ S ⊆ D, S.card = n ∧ hs_inv G D S) :
    ∃ s : hs_Selector (α := α) n, ∀ (g : G) D, s.val (g • D) = g • s.val D := by
  classical
  have hC (D : Finset α) : ∃ S ⊆ D, S.card = min n D.card ∧ hs_inv G D S := by
    by_cases hd : n < D.card
    · simpa only [min_eq_left hd.le] using h D hd
    · exact ⟨D, Subset.rfl, by omega, fun _ hg => hg⟩
  let c (D : Finset α) := Classical.choose (hC D)
  have hc (D) := Classical.choose_spec (hC D)
  let r₀ (T : Set (Finset α)) : Finset α := if h : T.Nonempty then Classical.choose h else ∅
  let r (D : Finset α) := r₀ (MulAction.orbit G D)
  have hr (D : Finset α) : r D ∈ MulAction.orbit G D := by
    have h : (MulAction.orbit G D).Nonempty := ⟨D,MulAction.mem_orbit_self D⟩
    simp only [r,r₀,dite_eq_left h]
    exact Classical.choose_spec h
  have hr_eq (g : G) (D : Finset α) : r (g • D) = r D :=
    congrArg r₀ (MulAction.orbit_smul g D)
  have hU (D : Finset α) : ∃ g : G, g • r D = D :=
    MulAction.mem_orbit_iff.mp (MulAction.mem_orbit_symm.mp (hr D))
  let u (D : Finset α) := Classical.choose (hU D)
  have hu (D) : u D • r D = D := Classical.choose_spec (hU D)
  refine ⟨⟨fun D => u D • c (r D), ?_, ?_⟩, ?_⟩
  · intro D
    calc u D • c (r D) ⊆ u D • r D := smul_finset_subset_smul_finset (hc _).1
         _ = D := hu D
  · intro D
    have he : (r D).card = D.card := (card_smul_finset (u D) (r D)).symm.trans (congrArg Finset.card (hu D))
    rw [card_smul_finset, (hc _).2.1, he]
  · intro g D
    change u (g • D) • c (r (g • D)) = g • (u D • c (r D))
    rw [hr_eq]
    have he : u (g • D) • r D = g • D := by rw [← hr_eq g D, hu]
    have hk : ((u (g • D))⁻¹ * (g * u D)) • r D = r D := by
      calc
        _ = (u (g • D))⁻¹ • (g • D) := by rw [mul_smul,mul_smul,hu]
        _ = (u (g • D))⁻¹ • (u (g • D) • r D) := congrArg ((u (g • D))⁻¹ • ·) he.symm
        _ = _ := inv_smul_smul _ _
    have hi := (hc (r D)).2.2 _ hk
    rw [mul_smul, mul_smul] at hi
    calc
      _ = u (g • D) • ((u (g • D))⁻¹ • (g • (u D • c (r D)))) := by rw [hi]
      _ = _ := smul_inv_smul _ _

/-- 自同构群及其公共不动点。 -/
def hs_aut {n : ℕ} (s : hs_Selector (α := α) n) : Subgroup (Equiv.Perm α) where
  carrier := {g | ∀ D, s.val (g • D) = g • s.val D}
  one_mem' := by simp
  mul_mem' := by
    intro g k hg hk D
    rw [mul_smul, hg, hk, mul_smul]
  inv_mem' := by
    intro g hg D
    have he := hg (g⁻¹ • D)
    rw [smul_inv_smul] at he
    rw [he, inv_smul_smul]

def hs_fixed (H : Subgroup (Equiv.Perm α)) : Prop := ∃ x : α, ∀ g : H, g • x = x

/-- §10 的有限判定条件：对所有无公共不动点的置换子群检查轨道和。 -/
theorem hs_finite_criterion (n : ℕ) :
    (∀ s : hs_Selector (α := α) n, hs_fixed (hs_aut s)) ↔
    ∀ H : Subgroup (Equiv.Perm α), ¬ hs_fixed H →
      ∃ D : Finset α, n < D.card ∧
        ¬ ∃ T ⊆ hs_orbs H D, ∑ O ∈ T, O.card = n := by
  classical
  constructor
  · intro h H hH
    by_contra! hn
    have hs (D : Finset α) (hd : n < D.card) :=
      (hs_orbit_sum (G := H) D n).mpr (hn D hd)
    obtain ⟨s,he⟩ := hs_equivariant (G := H) n hs
    obtain ⟨x,hx⟩ := h s
    refine hH ⟨x,fun g => ?_⟩
    exact hx ⟨g, he g⟩
  · intro h s
    by_contra hn
    obtain ⟨D,hd,hD⟩ := h (hs_aut s) hn
    apply hD
    apply (hs_orbit_sum (G := hs_aut s) D n).mp
    refine ⟨s.val D, s.sub D, by rw [s.card,min_eq_left hd.le], ?_⟩
    intro g hg
    have he : s.val (g • D) = g • s.val D := g.property D
    rw [hg] at he
    exact he.symm


/-- 三个循环长度分别为 3、3、5 的无不动点置换。 -/
def hs_g : Equiv.Perm (Fin 11) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 *
  Equiv.swap 3 4 * Equiv.swap 4 5 *
  Equiv.swap 6 7 * Equiv.swap 7 8 * Equiv.swap 8 9 * Equiv.swap 9 10

def hs_H : Subgroup (Equiv.Perm (Fin 11)) := Subgroup.zpowers hs_g

theorem hs_g15 : hs_g ^ (15 : ℕ) = 1 := by decide +kernel

theorem hs_nofix : ¬ hs_fixed hs_H := by
  rintro ⟨x,hx⟩
  have hg : hs_g • x = x := hx ⟨hs_g,Subgroup.mem_zpowers hs_g⟩
  exact (show ∀ y : Fin 11, hs_g • y ≠ y from by decide +kernel) x hg

theorem hs_H_pow (g : hs_H) : ∃ k : Fin 15, (g : Equiv.Perm (Fin 11)) = hs_g ^ k.val := by
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp g.property
  have h := orderOf_dvd_of_pow_eq_one hs_g15
  have h' : (orderOf hs_g : ℤ) ∣ 15 := by exact_mod_cast h
  have h0 : 0 ≤ i % 15 := Int.emod_nonneg _ (by decide)
  have h1 : i % 15 < 15 := Int.emod_lt_of_pos _ (by decide)
  refine ⟨⟨(i % 15).toNat, by omega⟩, ?_⟩
  rw [← hi, ← zpow_natCast, Int.toNat_of_nonneg h0]
  calc
    _ = hs_g ^ (i % (orderOf hs_g : ℤ)) := (zpow_mod_orderOf _ _).symm
    _ = hs_g ^ ((i % 15) % (orderOf hs_g : ℤ)) := by rw [Int.emod_emod_of_dvd _ h']
    _ = _ := zpow_mod_orderOf _ _

def hs_cycle (x : Fin 11) : ℕ := if x.val < 3 then 0 else if x.val < 6 then 1 else 2

def hs_D (x y : Fin 11) : Finset (Fin 11) := (univ.erase x).erase y

/-- 若删去一或两点，稳定子逐点固定该点所在的素数长循环。
    从该循环保留的点中删去恰好所需的余数。 -/
def hs_S (x y : Fin 11) : Finset (Fin 11) :=
  SDiff.sdiff (hs_D x y) (((List.finRange 11).filter fun z => z != x && z != y &&
    hs_cycle z == hs_cycle x).take (if x = y then 2 else 1)).toFinset

private theorem hs_pair : ∀ x y : Fin 11,
    (hs_S x y).card = 8 ∧
    ∀ k : Fin 15, hs_g ^ k.val • hs_D x y = hs_D x y →
      hs_g ^ k.val • hs_S x y = hs_S x y := by
  intro x
  fin_cases x <;> decide +kernel

def hs_S₀ : Finset (Fin 11) := {3,4,5,6,7,8,9,10}

private theorem hs_full : hs_S₀.card = 8 ∧
    ∀ k : Fin 15, hs_g ^ k.val • hs_S₀ = hs_S₀ := by decide +kernel

/-- 每个大于八点的集合，均具有稳定子不变的八点选集。 -/
theorem hs_local (D : Finset (Fin 11)) (hD : 8 < D.card) :
    ∃ S ⊆ D, S.card = 8 ∧ hs_inv hs_H D S := by
  by_cases he : D = univ
  · refine ⟨hs_S₀, he ▸ subset_univ _, hs_full.1, ?_⟩
    intro g _
    obtain ⟨k,hk⟩ := hs_H_pow g
    change (g : Equiv.Perm (Fin 11)) • hs_S₀ = hs_S₀
    rw [hk]
    exact hs_full.2 k
  have hc : Dᶜ.card = 1 ∨ Dᶜ.card = 2 := by
    have h₀ := Finset.card_compl D
    simp only [Fintype.card_fin] at h₀
    have h₁ : D.card < 11 := by simpa using (Finset.card_lt_iff_ne_univ D).mpr he
    omega
  have hxy : ∃ x y, D = hs_D x y := by
    rcases hc with hc|hc
    · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hc
      refine ⟨x,x,?_⟩
      ext z
      have h : z ∈ D ↔ z ∉ Dᶜ := by simp
      rw [h,hx]
      simp [hs_D]
    · obtain ⟨x,y,-,hx⟩ := Finset.card_eq_two.mp hc
      refine ⟨x,y,?_⟩
      ext z
      have h : z ∈ D ↔ z ∉ Dᶜ := by simp
      rw [h,hx]
      simp [hs_D,and_comm]
  obtain ⟨x,y,rfl⟩ := hxy
  have h := hs_pair x y
  refine ⟨hs_S x y,sdiff_subset,h.1,?_⟩
  intro g hg
  obtain ⟨k,hk⟩ := hs_H_pow g
  change (g : Equiv.Perm (Fin 11)) • hs_D x y = hs_D x y at hg
  change (g : Equiv.Perm (Fin 11)) • hs_S x y = hs_S x y
  rw [hk] at hg ⊢
  exact h.2 k hg

/-- (8,11) 的有限反例：存在八选器，其整个自同构群无公共不动点。 -/
theorem hs_counterexample : ∃ s : hs_Selector (α := Fin 11) 8,
    ¬ hs_fixed (hs_aut s) := by
  obtain ⟨s,h⟩ := hs_equivariant (G := hs_H) 8 hs_local
  refine ⟨s,?_⟩
  rintro ⟨x,hx⟩
  exact hs_nofix ⟨x,fun g => hx ⟨g,h g⟩⟩

/-- 直接枚举所有有限选择器表；无需不可计算的判定实例。 -/
def hs_check (n m : ℕ) : Bool := decide (
  ∀ f : Finset (Fin m) → Finset (Fin m),
    (∀ D, f D ⊆ D ∧ (f D).card = min n D.card) →
    ∃ x : Fin m, ∀ g : Equiv.Perm (Fin m),
      (∀ D, f (g • D) = g • f D) → g • x = x)

theorem hs_check_correct (n m : ℕ) : hs_check n m = true ↔
    ∀ s : hs_Selector (α := Fin m) n, hs_fixed (hs_aut s) := by
  unfold hs_check
  rw [decide_eq_true_eq]
  constructor
  · intro h s
    obtain ⟨x,hx⟩ := h s.val (fun D => ⟨s.sub D,s.card D⟩)
    exact ⟨x,fun g => hx g g.property⟩
  · intro h f hf
    let s : hs_Selector (α := Fin m) n := ⟨f,fun D => (hf D).1,fun D => (hf D).2⟩
    obtain ⟨x,hx⟩ := h s
    exact ⟨x,fun g hg => hx ⟨g,hg⟩⟩

theorem hs_check_8_11 : hs_check 8 11 = false := by
  cases h : hs_check 8 11
  · rfl
  · obtain ⟨s,hs⟩ := hs_counterexample
    exact False.elim (hs ((hs_check_correct 8 11).mp h s))

end RamseySelection
