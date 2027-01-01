import KhDefs
import KhCoprime
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# 双生障碍引理（PaperProof.md §1）

`S` 为 `n-1` 元集，`x,y ∉ S` 互为双生且 `insert x S` 上的部分同构
都可延拓时（`n ≥ 5`）导出矛盾：奇阶核 `K`、Klein 四元群 `V` 在
`S` 上的作用经 Sylow 提升为两个交换对合，再用互素生成引理。
-/

namespace Kh

open Equiv Function

variable {n : ℕ} {β : Type*} [DecidableEq β] [Fintype β]

/-- 枚举：`n` 元集给出单射元组 `Fin n → β`，像恰为该集。 -/
theorem kh_enum {A : Finset β} (hA : A.card = n) :
    ∃ t : Fin n → β, Injective t ∧ (∀ i, t i ∈ A) ∧ ∀ a ∈ A, ∃ i, t i = a := by
  classical
  let e := A.equivFinOfCardEq hA
  refine ⟨fun i => (e.symm i : β), ?_, fun i => (e.symm i).2, ?_⟩
  · exact Subtype.coe_injective.comp e.symm.injective
  · intro a ha
    exact ⟨e ⟨a, ha⟩, by simp [e]⟩

/-- 自同构在单射元组上交换两点、固定其余点，与奇偶性矛盾。 -/
theorem kh_swap_contra {B : Ht n β} {g : Perm β} (hg : Aut B g)
    {t : Fin n → β} (ht : Injective t) {i j : Fin n} (hij : i ≠ j)
    (hi : g (t i) = t j) (hj : g (t j) = t i)
    (hfix : ∀ k, k ≠ i → k ≠ j → g (t k) = t k) : False := by
  have hcomp : g ∘ t = t ∘ Equiv.swap i j := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [hi]
    · by_cases hkj : k = j
      · subst hkj; simp [hj]
      · simp [hfix k hki hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hpar := aut_par_eq_zero hg ht hcomp
  rw [par_swap hij] at hpar
  exact absurd hpar (by decide)

/-- `K`：固定 `S` 逐点的自同构群。 -/
def kh_K (B : Ht n β) (S : Finset β) : Subgroup (Perm β) where
  carrier := {g | Aut B g ∧ ∀ a ∈ S, g a = a}
  one_mem' := ⟨aut_one B, fun a _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨hg, hgf⟩ ⟨hh, hhf⟩
    exact ⟨aut_mul hg hh, fun a ha => by
      simp [Equiv.Perm.mul_apply, hhf a ha, hgf a ha]⟩
  inv_mem' := by
    rintro g ⟨hg, hgf⟩
    refine ⟨aut_inv hg, fun a ha => ?_⟩
    have h := hgf a ha
    nth_rewrite 1 [← h]; exact Equiv.symm_apply_apply g a

theorem kh_mem_K {B : Ht n β} {S : Finset β} {g : Perm β} :
    g ∈ kh_K B S ↔ Aut B g ∧ ∀ a ∈ S, g a = a := Iff.rfl

/-- `H`：固定 `x`、保 `S`、在 `S` 上与 `V` 中某元一致的自同构群。
`hV` 为 `V` 保 `S`（逆元封闭要用）。 -/
def kh_H (B : Ht n β) (S : Finset β) (x : β) (V : Subgroup (Perm β))
    (hV : ∀ v ∈ V, ∀ a ∈ S, v a ∈ S) : Subgroup (Perm β) where
  carrier := {g | Aut B g ∧ g x = x ∧ (∀ a ∈ S, g a ∈ S) ∧
    ∃ v ∈ V, ∀ a ∈ S, g a = v a}
  one_mem' := ⟨aut_one B, rfl, fun a ha => ha, 1, V.one_mem, fun a _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨hg, hgx, hgS, v, hv, hgv⟩ ⟨hh, hhx, hhS, w, hw, hhw⟩
    refine ⟨aut_mul hg hh, by rw [Equiv.Perm.mul_apply, hhx, hgx],
      fun a ha => hgS _ (hhS a ha), v * w, V.mul_mem hv hw, fun a ha => ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hhw a ha, hgv _ (hV w hw a ha)]
  inv_mem' := by
    rintro g ⟨hg, hgx, hgS, v, hv, hgv⟩
    have hpre : ∀ a ∈ S, ∃ a' ∈ S, g a' = a := by
      intro a ha
      refine ⟨v⁻¹ a, hV _ (V.inv_mem hv) a ha, ?_⟩
      rw [hgv _ (hV _ (V.inv_mem hv) a ha)]; simp
    have hinvS : ∀ a ∈ S, g⁻¹ a ∈ S := by
      intro a ha
      obtain ⟨a', ha', hga'⟩ := hpre a ha
      have : g⁻¹ a = a' := by
        apply g.injective
        simp [hga']
      rw [this]; exact ha'
    refine ⟨aut_inv hg, ?_, hinvS, v⁻¹, V.inv_mem hv, fun a ha => ?_⟩
    · nth_rewrite 1 [← hgx]; exact Equiv.symm_apply_apply g x
    · apply v.injective
      show v (g⁻¹ a) = v (v⁻¹ a)
      rw [← hgv _ (hinvS a ha)]; simp

theorem kh_mem_H {B : Ht n β} {S : Finset β} {x : β} {V : Subgroup (Perm β)}
    {hV : ∀ v ∈ V, ∀ a ∈ S, v a ∈ S} {g : Perm β} :
    g ∈ kh_H B S x V hV ↔ Aut B g ∧ g x = x ∧ (∀ a ∈ S, g a ∈ S) ∧
      ∃ v ∈ V, ∀ a ∈ S, g a = v a := Iff.rfl

/-- `φ : H →* V`，取在 `S` 上与之 agree 的 `V` 元；
`hfix`（`V` 固定 `S` 补集）保证唯一性从而同态性。 -/
noncomputable def kh_phi (B : Ht n β) (S : Finset β) (x : β)
    (V : Subgroup (Perm β)) (hV : ∀ v ∈ V, ∀ a ∈ S, v a ∈ S)
    (hfix : ∀ v ∈ V, ∀ z ∉ S, v z = z) :
    kh_H B S x V hV →* V where
  toFun g := ⟨Classical.choose g.2.2.2.2,
    (Classical.choose_spec g.2.2.2.2).1⟩
  map_one' := by
    apply Subtype.ext
    ext z
    by_cases hz : z ∈ S
    · have h := (Classical.choose_spec
        (⟨1, (kh_H B S x V hV).one_mem⟩ : kh_H B S x V hV).2.2.2.2).2 z hz
      simpa using h.symm
    · simpa using hfix _ (Classical.choose_spec
        (⟨1, (kh_H B S x V hV).one_mem⟩ : kh_H B S x V hV).2.2.2.2).1 z hz
  map_mul' := by
    intro g h
    apply Subtype.ext
    ext z
    by_cases hz : z ∈ S
    · have hgh := (Classical.choose_spec (g * h).2.2.2.2).2 z hz
      have hg := (Classical.choose_spec g.2.2.2.2).2
        (Classical.choose h.2.2.2.2 z)
        (hV _ (Classical.choose_spec h.2.2.2.2).1 z hz)
      have hh := (Classical.choose_spec h.2.2.2.2).2 z hz
      show Classical.choose (g * h).2.2.2.2 z =
        (Classical.choose g.2.2.2.2 * Classical.choose h.2.2.2.2) z
      rw [Equiv.Perm.mul_apply, ← hgh, ← hg, ← hh]
      rfl
    · show Classical.choose (g * h).2.2.2.2 z =
        (Classical.choose g.2.2.2.2 * Classical.choose h.2.2.2.2) z
      rw [hfix _ (Classical.choose_spec (g * h).2.2.2.2).1 z hz,
        Equiv.Perm.mul_apply,
        hfix _ (Classical.choose_spec h.2.2.2.2).1 z hz,
        hfix _ (Classical.choose_spec g.2.2.2.2).1 z hz]

theorem kh_phi_spec {B : Ht n β} {S : Finset β} {x : β}
    {V : Subgroup (Perm β)} {hV : ∀ v ∈ V, ∀ a ∈ S, v a ∈ S}
    {hfix : ∀ v ∈ V, ∀ z ∉ S, v z = z}
    (g : kh_H B S x V hV) {a : β} (ha : a ∈ S) :
    (kh_phi B S x V hV hfix g : Perm β) a = g.1 a :=
  ((Classical.choose_spec g.2.2.2.2).2 a ha).symm

/-- 双生障碍引理。 -/
theorem twin_obstruction {n : ℕ} (hn : 5 ≤ n) {β : Type*} [DecidableEq β] [Fintype β]
    (B : Ht n β) (S : Finset β) (hS : S.card = n - 1)
    {x y : β} (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (htwin : ∀ t : Fin n → β, Injective t → (∀ i, t i ∈ insert x S) →
      B.ω (Equiv.swap x y ∘ t) = B.ω t)
    (hext : ∀ f : β → β, PartialIso B (insert x S) f →
      (∀ a ∈ insert x S, f a ∈ insert y S) →
      ∃ g : Perm β, Aut B g ∧ ∀ a ∈ insert x S, g a = f a) : False := by
  classical
  -- 第 2 步准备：取 W ⊆ S，|W| = 4，W = {a,b,c,d}
  obtain ⟨W, hWS, hWcard⟩ := Finset.exists_subset_card_eq
    (s := S) (n := 4) (by rw [hS]; omega)
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ :=
    Finset.card_eq_four.mp hWcard
  have haS : a ∈ S := hWS (by simp)
  have hbS : b ∈ S := hWS (by simp)
  have hcS : c ∈ S := hWS (by simp)
  have hdS : d ∈ S := hWS (by simp)
  set e₁ : Perm β := Equiv.swap a b * Equiv.swap c d with he₁def
  set e₂ : Perm β := Equiv.swap a c * Equiv.swap b d with he₂def
  -- e₁、e₂ 的取值表
  have he₁a : e₁ a = b := by
    simp [he₁def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  have he₁b : e₁ b = a := by
    simp [he₁def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  have he₁c : e₁ c = d := by
    simp [he₁def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  have he₁d : e₁ d = c := by
    simp [he₁def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  have he₂a : e₂ a = c := by
    simp [he₂def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  have he₂c : e₂ c = a := by
    simp [he₂def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  have he₂b : e₂ b = d := by
    simp [he₂def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  have he₂d : e₂ d = b := by
    simp [he₂def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  have he₁fix : ∀ z, z ≠ a → z ≠ b → z ≠ c → z ≠ d → e₁ z = z := by
    intro z hza hzb hzc hzd
    rw [he₁def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzc hzd,
      Equiv.swap_apply_of_ne_of_ne hza hzb]
  have he₂fix : ∀ z, z ≠ a → z ≠ b → z ≠ c → z ≠ d → e₂ z = z := by
    intro z hza hzb hzc hzd
    rw [he₂def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzb hzd,
      Equiv.swap_apply_of_ne_of_ne hza hzc]
  have hcases : ∀ z : β, z = a ∨ z = b ∨ z = c ∨ z = d ∨
      (z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d) := by
    intro z
    by_cases h1 : z = a <;> by_cases h2 : z = b <;>
      by_cases h3 : z = c <;> by_cases h4 : z = d <;> simp_all
  have he₁sq : e₁ * e₁ = 1 := by
    ext z
    rcases hcases z with rfl | rfl | rfl | rfl | ⟨h1, h2, h3, h4⟩
    · simp [Equiv.Perm.mul_apply, he₁a, he₁b]
    · simp [Equiv.Perm.mul_apply, he₁a, he₁b]
    · simp [Equiv.Perm.mul_apply, he₁c, he₁d]
    · simp [Equiv.Perm.mul_apply, he₁c, he₁d]
    · simp [Equiv.Perm.mul_apply, he₁fix z h1 h2 h3 h4]
  have he₂sq : e₂ * e₂ = 1 := by
    ext z
    rcases hcases z with rfl | rfl | rfl | rfl | ⟨h1, h2, h3, h4⟩
    · simp [Equiv.Perm.mul_apply, he₂a, he₂c]
    · simp [Equiv.Perm.mul_apply, he₂b, he₂d]
    · simp [Equiv.Perm.mul_apply, he₂a, he₂c]
    · simp [Equiv.Perm.mul_apply, he₂b, he₂d]
    · simp [Equiv.Perm.mul_apply, he₂fix z h1 h2 h3 h4]
  have hecomm : e₁ * e₂ = e₂ * e₁ := by
    ext z
    rcases hcases z with rfl | rfl | rfl | rfl | ⟨h1, h2, h3, h4⟩
    · simp [Equiv.Perm.mul_apply, he₁a, he₁b, he₁c, he₁d, he₂a, he₂b, he₂c, he₂d]
    · simp [Equiv.Perm.mul_apply, he₁a, he₁b, he₁c, he₁d, he₂a, he₂b, he₂c, he₂d]
    · simp [Equiv.Perm.mul_apply, he₁a, he₁b, he₁c, he₁d, he₂a, he₂b, he₂c, he₂d]
    · simp [Equiv.Perm.mul_apply, he₁a, he₁b, he₁c, he₁d, he₂a, he₂b, he₂c, he₂d]
    · simp [Equiv.Perm.mul_apply, he₁fix z h1 h2 h3 h4, he₂fix z h1 h2 h3 h4]
  -- V = ⟨e₁, e₂⟩，四元分类
  set V : Subgroup (Perm β) := Subgroup.closure {e₁, e₂} with hVdef
  have he₁V : e₁ ∈ V := Subgroup.subset_closure (by simp)
  have he₂V : e₂ ∈ V := Subgroup.subset_closure (by simp)
  have hVclass : ∀ v ∈ V, v = 1 ∨ v = e₁ ∨ v = e₂ ∨ v = e₁ * e₂ := by
    have h1 : e₁ * (e₁ * e₂) = e₂ := by rw [← mul_assoc, he₁sq, one_mul]
    have h2 : e₂ * (e₁ * e₂) = e₁ := by
      rw [← mul_assoc, hecomm.symm, mul_assoc, he₂sq, mul_one]
    have h3 : (e₁ * e₂) * e₁ = e₂ := by
      rw [mul_assoc, hecomm.symm, ← mul_assoc, he₁sq, one_mul]
    have h4 : (e₁ * e₂) * e₂ = e₁ := by rw [mul_assoc, he₂sq, mul_one]
    have h5 : (e₁ * e₂) * (e₁ * e₂) = 1 := by
      rw [mul_assoc e₁ e₂ (e₁ * e₂), ← mul_assoc e₂ e₁ e₂, hecomm.symm,
        mul_assoc e₁ e₂ e₂, he₂sq, mul_one, he₁sq]
    have hinv₁ : e₁⁻¹ = e₁ := (eq_inv_of_mul_eq_one_left he₁sq).symm
    have hinv₂ : e₂⁻¹ = e₂ := (eq_inv_of_mul_eq_one_left he₂sq).symm
    have hinv₁₂ : (e₁ * e₂)⁻¹ = e₁ * e₂ := by
      rw [mul_inv_rev, hinv₁, hinv₂, hecomm]
    intro v hv
    induction hv using Subgroup.closure_induction with
    | mem v hv =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    | one => exact Or.inl rfl
    | mul u w _ _ hu hw =>
      rcases hu with rfl | rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl | rfl <;>
        simp [he₁sq, he₂sq, hecomm.symm, h1, h2, h3, h4, h5]
    | inv u _ hu =>
      rcases hu with rfl | rfl | rfl | rfl <;>
        simp [hinv₁, hinv₂, hinv₁₂]
  -- V 的阶为 4（四元在 a 处取值 a,b,c,d 两两不同）
  have he₁₂a : (e₁ * e₂) a = d := by
    rw [Equiv.Perm.mul_apply, he₂a, he₁c]
  have hd1 : (1 : Perm β) ≠ e₁ := fun h => hab (by rw [← he₁a, ← h]; rfl)
  have hd2 : (1 : Perm β) ≠ e₂ := fun h => hac (by rw [← he₂a, ← h]; rfl)
  have hd3 : (1 : Perm β) ≠ e₁ * e₂ := fun h => had (by rw [← he₁₂a, ← h]; rfl)
  have happly : ∀ {u v : Perm β}, u = v → ∀ z, u z = v z :=
    fun h z => by rw [h]
  have hd4 : e₁ ≠ e₂ := fun h => hbc (by
    have h2 := happly h a; rw [he₁a, he₂a] at h2; exact h2)
  have hd5 : e₁ ≠ e₁ * e₂ := fun h => hbd (by
    have h2 := happly h a; rw [he₁a, he₁₂a] at h2; exact h2)
  have hd6 : e₂ ≠ e₁ * e₂ := fun h => hcd (by
    have h2 := happly h a; rw [he₂a, he₁₂a] at h2; exact h2)
  have hVcard : Nat.card V = 4 := by
    have hVset : (V : Set (Perm β)) = {1, e₁, e₂, e₁ * e₂} := by
      ext v
      constructor
      · intro hv
        rcases hVclass v hv with rfl | rfl | rfl | rfl <;> simp
      · intro hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact V.one_mem
        · exact he₁V
        · exact he₂V
        · exact V.mul_mem he₁V he₂V
    show Nat.card (V : Set (Perm β)) = 4
    rw [Nat.card_coe_set_eq, hVset,
      Set.ncard_insert_of_notMem (by simp [hd1, hd2, hd3]),
      Set.ncard_insert_of_notMem (by simp [hd4, hd5]),
      Set.ncard_insert_of_notMem (by simp [hd6]), Set.ncard_singleton]
  -- V 固定 W 补集、保 S、固定 S 补集
  have hVfixW : ∀ v ∈ V, ∀ z, z ≠ a → z ≠ b → z ≠ c → z ≠ d → v z = z := by
    intro v hv z h1 h2 h3 h4
    rcases hVclass v hv with rfl | rfl | rfl | rfl
    · rfl
    · exact he₁fix z h1 h2 h3 h4
    · exact he₂fix z h1 h2 h3 h4
    · rw [Equiv.Perm.mul_apply, he₂fix z h1 h2 h3 h4, he₁fix z h1 h2 h3 h4]
  have hVpresS : ∀ v ∈ V, ∀ z ∈ S, v z ∈ S := by
    intro v hv z hz
    by_cases hzW : z = a ∨ z = b ∨ z = c ∨ z = d
    · -- z ∈ W 时 v z ∈ W：否则 v⁻¹ 固定 v z，得 v z = z ∈ W 矛盾
      by_contra hnot
      have hne : v z ≠ a ∧ v z ≠ b ∧ v z ≠ c ∧ v z ≠ d := by
        refine ⟨fun h => hnot (h ▸ haS), fun h => hnot (h ▸ hbS),
          fun h => hnot (h ▸ hcS), fun h => hnot (h ▸ hdS)⟩
      have hfix := hVfixW v⁻¹ (V.inv_mem hv) (v z) hne.1 hne.2.1 hne.2.2.1 hne.2.2.2
      have : z = v z := by
        have h1 : v⁻¹ (v z) = z := Equiv.symm_apply_apply v z
        rw [hfix] at h1
        exact h1.symm
      exact hnot (this ▸ hz)
    · push_neg at hzW
      rw [hVfixW v hv z hzW.1 hzW.2.1 hzW.2.2.1 hzW.2.2.2]
      exact hz
  have hVfixS : ∀ v ∈ V, ∀ z ∉ S, v z = z := by
    intro v hv z hz
    exact hVfixW v hv z (fun h => hz (h ▸ haS)) (fun h => hz (h ▸ hbS))
      (fun h => hz (h ▸ hcS)) (fun h => hz (h ▸ hdS))
  -- 第 1 步：K 奇阶
  set K : Subgroup (Perm β) := kh_K B S with hKdef
  have happly : ∀ {u v : Perm β}, u = v → ∀ z, u z = v z :=
    fun h z => by rw [h]
  have hKodd : Odd (Nat.card K) := by
    by_contra hodd
    have h2dvd : 2 ∣ Nat.card K := by
      by_contra hnd
      exact hodd ⟨Nat.card K / 2, by omega⟩
    obtain ⟨g, hgord⟩ := exists_prime_orderOf_dvd_card (G := K) 2
      (by simpa [Nat.card_eq_fintype_card] using h2dvd)
    obtain ⟨hgAut, hgfix⟩ := kh_mem_K.mp g.2
    have hg1 : g.1 ≠ 1 := by
      intro h
      have hgg : g = 1 := Subtype.ext h
      rw [hgg] at hgord
      simp at hgord
    obtain ⟨u, hu⟩ : ∃ u, g.1 u ≠ u := by
      by_contra h
      push Not at h
      exact hg1 (Equiv.ext h)
    set v : β := g.1 u with hvdef
    have huv : u ≠ v := hu.symm
    have huS : u ∉ S := fun h => hu (hgfix u h)
    have hgsq : g.1 * g.1 = 1 := by
      have h : g * g = 1 := by
        rw [← pow_two, ← hgord]
        exact pow_orderOf_eq_one g
      exact congrArg Subtype.val h
    have hgv : g.1 v = u := by
      have h2 := happly hgsq u
      rwa [Equiv.Perm.mul_apply] at h2
    have hvS : v ∉ S := fun h => huv (by rw [← hgv]; exact hgfix v h)
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq
      (s := S) (n := n - 2) (by rw [hS]; omega)
    have hAcard : (insert u (insert v T)).card = n := by
      rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, not_or]
            exact ⟨huv, fun h => huS (hTS h)⟩),
        Finset.card_insert_of_notMem (fun h => hvS (hTS h)), hTcard]
      omega
    obtain ⟨t, htinj, htmem, htsurj⟩ := kh_enum hAcard
    obtain ⟨iu, hiu⟩ := htsurj u (by simp)
    obtain ⟨iv, hiv⟩ := htsurj v (by simp)
    refine kh_swap_contra hgAut htinj (i := iu) (j := iv) ?_ ?_ ?_ ?_
    · intro h
      exact huv (by rw [← hiu, ← hiv, h])
    · rw [hiu, hiv]
    · rw [hiv, hiu]; exact hgv
    · intro k hk1 hk2
      have hmem := htmem k
      simp only [Finset.mem_insert] at hmem
      rcases hmem with h | h | h
      · exact absurd (htinj (by rw [h, hiu])) hk1
      · exact absurd (htinj (by rw [h, hiv])) hk2
      · exact hgfix _ (hTS h)
  -- τ：双生对换的延拓，τ ∈ K，τ x = y（第 6 步的 g，提前取用）
  have hcard_insert : (insert x S).card = n := by
    rw [Finset.card_insert_of_notMem hx, hS]; omega
  have hsurj_insert : ∀ t : Fin n → β, Injective t →
      (∀ i, t i ∈ insert x S) → ∀ z ∈ insert x S, ∃ i, t i = z := by
    intro t ht hmem z hz
    have himg : Finset.univ.image t = insert x S := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw
        obtain ⟨i, rfl⟩ := hw
        exact hmem i
      · rw [hcard_insert, Finset.card_image_of_injective _ ht,
          Finset.card_univ, Fintype.card_fin]
    have hz2 : z ∈ Finset.univ.image t := himg.symm ▸ hz
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz2
    exact hz2
  obtain ⟨τ, hτAut, hτagree⟩ := hext (Equiv.swap x y)
    ⟨(Equiv.swap x y).injective.injOn, htwin⟩
    (by
      intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · simp
      · rw [Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hx hz)
          (by rintro rfl; exact hy hz)]
        exact Finset.mem_insert_of_mem hz)
  have hτx : τ x = y := by
    have h := hτagree x (by simp)
    simpa using h
  have hτS : ∀ a ∈ S, τ a = a := by
    intro a ha
    have h := hτagree a (Finset.mem_insert_of_mem ha)
    rwa [Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hx ha)
      (by rintro rfl; exact hy ha)] at h
  have hτK : τ ∈ K := kh_mem_K.mpr ⟨hτAut, hτS⟩
  have hτinvS : ∀ a ∈ S, τ⁻¹ a = a := by
    intro a ha
    nth_rewrite 1 [← hτS a ha]
    exact Equiv.symm_apply_apply τ a
  have hτinvy : τ⁻¹ y = x := by
    rw [← hτx]
    exact Equiv.symm_apply_apply τ x
  -- 第 3 步准备：e₁、e₂ 型双对换保持 ω（指标置换为两个对换之积，偶）
  have hgen : ∀ {p q r s : β}, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
      p ∈ S → q ∈ S → r ∈ S → s ∈ S →
      ∀ t : Fin n → β, Injective t → (∀ i, t i ∈ insert x S) →
      B.ω ((Equiv.swap p q * Equiv.swap r s) ∘ t) = B.ω t := by
    intro p q r s hpq hpr hps hqr hqs hrs hpS hqS hrS hsS t ht hmem
    obtain ⟨ip, hip⟩ := hsurj_insert t ht hmem p (Finset.mem_insert_of_mem hpS)
    obtain ⟨iq, hiq⟩ := hsurj_insert t ht hmem q (Finset.mem_insert_of_mem hqS)
    obtain ⟨ir, hir⟩ := hsurj_insert t ht hmem r (Finset.mem_insert_of_mem hrS)
    obtain ⟨is, his⟩ := hsurj_insert t ht hmem s (Finset.mem_insert_of_mem hsS)
    have hne : ip ≠ iq ∧ ip ≠ ir ∧ ip ≠ is ∧ iq ≠ ir ∧ iq ≠ is ∧ ir ≠ is :=
      ⟨fun h => hpq (by rw [← hip, ← hiq, h]),
       fun h => hpr (by rw [← hip, ← hir, h]),
       fun h => hps (by rw [← hip, ← his, h]),
       fun h => hqr (by rw [← hiq, ← hir, h]),
       fun h => hqs (by rw [← hiq, ← his, h]),
       fun h => hrs (by rw [← hir, ← his, h])⟩
    set σ : Perm (Fin n) := Equiv.swap ip iq * Equiv.swap ir is with hσdef
    have hcomp : (Equiv.swap p q * Equiv.swap r s) ∘ t = t ∘ σ := by
      funext i
      by_cases h1 : t i = p
      · have hi : i = ip := ht (by rw [h1, hip])
        show (Equiv.swap p q * Equiv.swap r s) (t i) = t (σ i)
        rw [hi]
        have hσ : σ ip = iq := by
          rw [hσdef, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hne.2.1 hne.2.2.1]
          exact Equiv.swap_apply_left ip iq
        rw [hσ, hiq, hip, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hpr hps]
        exact Equiv.swap_apply_left p q
      · by_cases h2 : t i = q
        · have hi : i = iq := ht (by rw [h2, hiq])
          show (Equiv.swap p q * Equiv.swap r s) (t i) = t (σ i)
          rw [hi]
          have hσ : σ iq = ip := by
            rw [hσdef, Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne hne.2.2.2.1 hne.2.2.2.2.1]
            exact Equiv.swap_apply_right ip iq
          rw [hσ, hip, hiq, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hqr hqs]
          exact Equiv.swap_apply_right p q
        · by_cases h3 : t i = r
          · have hi : i = ir := ht (by rw [h3, hir])
            show (Equiv.swap p q * Equiv.swap r s) (t i) = t (σ i)
            rw [hi]
            have hσ : σ ir = is := by
              rw [hσdef, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne (Ne.symm hne.2.2.1)
                  (Ne.symm hne.2.2.2.2.1)]
            rw [hσ, his, hir, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (Ne.symm hps) (Ne.symm hqs)]
          · by_cases h4 : t i = s
            · have hi : i = is := ht (by rw [h4, his])
              show (Equiv.swap p q * Equiv.swap r s) (t i) = t (σ i)
              rw [hi]
              have hσ : σ is = ir := by
                rw [hσdef, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne (Ne.symm hne.2.1)
                    (Ne.symm hne.2.2.2.1)]
              rw [hσ, hir, his, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne (Ne.symm hpr) (Ne.symm hqr)]
            · have hne_i : i ≠ ip ∧ i ≠ iq ∧ i ≠ ir ∧ i ≠ is :=
                ⟨fun h => h1 (by rw [h, hip]), fun h => h2 (by rw [h, hiq]),
                 fun h => h3 (by rw [h, hir]), fun h => h4 (by rw [h, his])⟩
              show (Equiv.swap p q * Equiv.swap r s) (t i) = t (σ i)
              have hσ : σ i = i := by
                rw [hσdef, Equiv.Perm.mul_apply,
                  Equiv.swap_apply_of_ne_of_ne hne_i.2.2.1 hne_i.2.2.2,
                  Equiv.swap_apply_of_ne_of_ne hne_i.1 hne_i.2.1]
              rw [hσ, Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne h3 h4,
                Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hcomp, B.alt t ht σ, hσdef, par_mul, par_swap hne.1,
      par_swap hne.2.2.2.2.2]
    rw [show (1 + 1 : ZMod 2) = 0 from by decide, add_zero]
  -- V 元是 insert x S 上的部分同构，且保 insert x S
  have hVmaps : ∀ v ∈ V, ∀ z ∈ insert x S, v z ∈ insert x S := by
    intro v hv z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with h | hz
    · rw [h, hVfixS v hv x hx]; exact Finset.mem_insert_self x S
    · exact Finset.mem_insert_of_mem (hVpresS v hv z hz)
  have hVpartial : ∀ v ∈ V, PartialIso B (insert x S) v := by
    intro v hv
    refine ⟨v.injective.injOn, fun t ht hmem => ?_⟩
    rcases hVclass v hv with rfl | rfl | rfl | rfl
    · simp
    · exact hgen hab hac had hbc hbd hcd haS hbS hcS hdS t ht hmem
    · exact hgen hac hab had hbc.symm hcd hbd haS hcS hbS hdS t ht hmem
    · have h2 := hgen hac hab had hbc.symm hcd hbd haS hcS hbS hdS t ht hmem
      have h1 := hgen hab hac had hbc hbd hcd haS hbS hcS hdS (⇑e₂ ∘ t)
        (e₂.injective.comp ht) (fun i => hVmaps e₂ he₂V (t i) (hmem i))
      show B.ω (⇑e₁ ∘ (⇑e₂ ∘ t)) = B.ω t
      rw [h1, h2]
  -- 第 3、4 步：H 与 φ，φ 满射（经 τ⁻¹ 复合落回固定 x 的延拓）
  set H : Subgroup (Perm β) := kh_H B S x V hVpresS with hHdef
  set φ : H →* V := kh_phi B S x V hVpresS hVfixS with hφdef
  have hφsurj : Surjective φ := by
    intro v
    -- f = swap x y ∘ v 是 insert x S → insert y S 的部分同构
    have hfpartial : PartialIso B (insert x S) (Equiv.swap x y ∘ v.1) := by
      refine ⟨((Equiv.swap x y).injective.comp v.1.injective).injOn,
        fun t ht hmem => ?_⟩
      show B.ω (Equiv.swap x y ∘ (⇑v.1 ∘ t)) = B.ω t
      rw [htwin (⇑v.1 ∘ t) (v.1.injective.comp ht)
        (fun i => hVmaps v.1 v.2 (t i) (hmem i))]
      exact (hVpartial v.1 v.2).2 t ht hmem
    obtain ⟨g, hgAut, hgagree⟩ := hext _ hfpartial (by
      intro z hz
      simp only [Finset.mem_insert] at hz
      show (Equiv.swap x y ∘ v.1) z ∈ insert y S
      rcases hz with h | hz
      · rw [h]
        simp [Function.comp_apply, hVfixS v.1 v.2 x hx]
      · have hvz : v.1 z ∈ S := hVpresS v.1 v.2 z hz
        rw [Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hx hvz)
            (by rintro rfl; exact hy hvz)]
        exact Finset.mem_insert_of_mem hvz)
    have hgx : g x = y := by
      have h := hgagree x (by simp)
      simpa [Function.comp_apply, hVfixS v.1 v.2 x hx] using h
    have hgS : ∀ a ∈ S, g a = v.1 a := by
      intro a ha
      have h := hgagree a (Finset.mem_insert_of_mem ha)
      rwa [Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne
          (by rintro rfl; exact hx (hVpresS v.1 v.2 a ha))
          (by rintro rfl; exact hy (hVpresS v.1 v.2 a ha))] at h
    -- g' = τ⁻¹ * g ∈ H 且 φ g' = v
    have hg'H : τ⁻¹ * g ∈ H := by
      refine kh_mem_H.mpr ⟨aut_mul (aut_inv hτAut) hgAut, ?_,
        fun a ha => ?_, v.1, v.2, fun a ha => ?_⟩
      · rw [Equiv.Perm.mul_apply, hgx, hτinvy]
      · rw [Equiv.Perm.mul_apply, hgS a ha, hτinvS _ (hVpresS v.1 v.2 a ha)]
        exact hVpresS v.1 v.2 a ha
      · rw [Equiv.Perm.mul_apply, hgS a ha, hτinvS _ (hVpresS v.1 v.2 a ha)]
    refine ⟨⟨τ⁻¹ * g, hg'H⟩, ?_⟩
    apply Subtype.ext
    ext z
    by_cases hz : z ∈ S
    · rw [kh_phi_spec ⟨τ⁻¹ * g, hg'H⟩ hz]
      show (τ⁻¹ * g) z = v.1 z
      rw [Equiv.Perm.mul_apply, hgS z hz, hτinvS _ (hVpresS v.1 v.2 z hz)]
    · rw [hVfixS _ (φ ⟨τ⁻¹ * g, hg'H⟩).2 z hz, hVfixS v.1 v.2 z hz]
  have hkerodd : Odd (Nat.card (MonoidHom.ker φ)) := by
    have hle : (MonoidHom.ker φ).map H.subtype ≤ K := by
      intro g hg
      simp only [Subgroup.mem_map, MonoidHom.mem_ker] at hg
      obtain ⟨g', hg'ker, rfl⟩ := hg
      refine kh_mem_K.mpr ⟨g'.2.1, fun a ha => ?_⟩
      show g'.1 a = a
      rw [← kh_phi_spec (hV := hVpresS) (hfix := hVfixS) g' ha, hg'ker]
      rfl
    have hdvd : Nat.card (MonoidHom.ker φ) ∣ Nat.card K := by
      rw [← Subgroup.card_map_of_injective H.subtype_injective]
      exact Subgroup.card_dvd_of_le hle
    exact kh_odd_of_dvd hKodd hdvd
  have hHcard : Nat.card H = 4 * Nat.card (MonoidHom.ker φ) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (MonoidHom.ker φ)
    have h2 : Nat.card (H ⧸ MonoidHom.ker φ) = 4 := by
      rw [Nat.card_congr
        (QuotientGroup.quotientKerEquivOfSurjective φ hφsurj).toEquiv, hVcard]
    rw [h1, h2]
  obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := H)
  have hPcard : Nat.card P = 4 := by
    rw [P.card_eq_multiplicity, hHcard]
    have hfact : (Nat.factorization (4 * Nat.card (MonoidHom.ker φ))) 2 = 2 := by
      rw [Nat.factorization_mul (by norm_num) Nat.card_pos.ne',
        Finsupp.add_apply]
      have h4 : (Nat.factorization 4) 2 = 2 := by
        have h44 : (4 : ℕ) = 2 ^ 2 := rfl
        rw [h44]
        exact Nat.factorization_pow_self Nat.prime_two
      have hodd0 : (Nat.factorization (Nat.card (MonoidHom.ker φ))) 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun h => by
          obtain ⟨k, hk⟩ := hkerodd
          obtain ⟨m, hm⟩ := h
          omega)
      rw [h4, hodd0, add_zero]
    rw [hfact]
    norm_num
  -- φ 在 Sylow 2-子群 P 上单射（交 ker 阶整除奇数与 4），故满射
  set ψ : (P : Subgroup H) →* V := φ.comp (P : Subgroup H).subtype with hψdef
  have hψinj : Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro u hu
    have hker : u.1 ∈ MonoidHom.ker φ := hu
    have hdvd1 : orderOf u.1 ∣ Nat.card (MonoidHom.ker φ) :=
      Subgroup.orderOf_dvd_natCard _ hker
    have hdvd2 : orderOf u.1 ∣ 4 := by
      have h2 := Subgroup.orderOf_dvd_natCard (P : Subgroup H) u.2
      rwa [hPcard] at h2
    have hcop : Nat.Coprime (Nat.card (MonoidHom.ker φ)) 4 := by
      have h2 : Nat.Coprime (Nat.card (MonoidHom.ker φ)) (2 ^ 2) :=
        hkerodd.coprime_two_right.pow_right 2
      exact h2
    have hord : orderOf u.1 = 1 :=
      Nat.eq_one_of_dvd_coprimes hcop hdvd1 hdvd2
    exact Subtype.ext (orderOf_eq_one_iff.mp hord)
  have hψsurj : Surjective ψ := by
    intro v
    have hrange : ψ.range = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [hVcard, ← hPcard]
      exact (Nat.card_congr (Equiv.ofInjective ψ hψinj)).symm
    have hv : v ∈ ψ.range := hrange.symm ▸ Subgroup.mem_top v
    obtain ⟨u, hu⟩ := hv
    exact ⟨u, hu⟩
  obtain ⟨p₁, hp₁⟩ := hψsurj ⟨e₁, he₁V⟩
  obtain ⟨p₂, hp₂⟩ := hψsurj ⟨e₂, he₂V⟩
  set E₁ : Perm β := p₁.1.1 with hE₁def
  set E₂ : Perm β := p₂.1.1 with hE₂def
  obtain ⟨hE₁Aut, hE₁x, hE₁S, -⟩ := kh_mem_H.mp p₁.1.2
  obtain ⟨hE₂Aut, hE₂x, hE₂S, -⟩ := kh_mem_H.mp p₂.1.2
  have hE₁val : ∀ a ∈ S, E₁ a = e₁ a := by
    intro a ha
    show p₁.1.1 a = e₁ a
    have hp₁' : kh_phi B S x V hVpresS hVfixS p₁.1 = ⟨e₁, he₁V⟩ := hp₁
    rw [← kh_phi_spec (hV := hVpresS) (hfix := hVfixS) p₁.1 ha, hp₁']
  have hE₂val : ∀ a ∈ S, E₂ a = e₂ a := by
    intro a ha
    show p₂.1.1 a = e₂ a
    have hp₂' : kh_phi B S x V hVpresS hVfixS p₂.1 = ⟨e₂, he₂V⟩ := hp₂
    rw [← kh_phi_spec (hV := hVpresS) (hfix := hVfixS) p₂.1 ha, hp₂']
  have hE₁sq : E₁ * E₁ = 1 := by
    have h : p₁ * p₁ = 1 := hψinj (by
      rw [map_mul, hp₁, map_one]
      apply Subtype.ext
      show e₁ * e₁ = 1
      exact he₁sq)
    have h2 := congrArg (fun u : (P : Subgroup H) => u.1.1) h
    simpa [hE₁def] using h2
  have hE₂sq : E₂ * E₂ = 1 := by
    have h : p₂ * p₂ = 1 := hψinj (by
      rw [map_mul, hp₂, map_one]
      apply Subtype.ext
      show e₂ * e₂ = 1
      exact he₂sq)
    have h2 := congrArg (fun u : (P : Subgroup H) => u.1.1) h
    simpa [hE₂def] using h2
  have hEcomm : E₁ * E₂ = E₂ * E₁ := by
    have h : p₁ * p₂ = p₂ * p₁ := hψinj (by
      rw [map_mul, map_mul, hp₁, hp₂]
      apply Subtype.ext
      show e₁ * e₂ = e₂ * e₁
      exact hecomm)
    have h2 := congrArg (fun u : (P : Subgroup H) => u.1.1) h
    simpa [hE₁def, hE₂def] using h2
  -- E₁、E₂ 正规化 K
  have hnorm : ∀ {E : Perm β}, Aut B E → E x = x → (∀ a ∈ S, E a ∈ S) →
      E * E = 1 → ∀ k ∈ K, E * k * E⁻¹ ∈ K := by
    intro E hEAut _ hES hEsq k hk
    obtain ⟨hkAut, hkfix⟩ := kh_mem_K.mp hk
    refine kh_mem_K.mpr ⟨aut_mul (aut_mul hEAut hkAut) (aut_inv hEAut),
      fun a ha => ?_⟩
    have hEinv : E⁻¹ = E := (eq_inv_of_mul_eq_one_left hEsq).symm
    show (E * k * E⁻¹) a = a
    rw [hEinv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      hkfix _ (hES a ha), ← Equiv.Perm.mul_apply, hEsq]
    rfl
  -- 第 5 步：与 E₁、E₂、E₁E₂ 之一交换的 K 元固定 x
  have hcentral : ∀ {E v : Perm β} {p q : β}, Aut B E → E x = x →
      (∀ a ∈ S, E a = v a) → p ∈ S → q ∈ S → p ≠ q → v p = q → v q = p →
      (∀ z ∈ S, z ≠ a → z ≠ b → z ≠ c → z ≠ d → v z = z) →
      ∀ k ∈ K, E * k = k * E → k x = x := by
    intro E v p q hEAut hEx hEv hpS hqS hpq hvp hvq hvfix k hk hcomm
    obtain ⟨hkAut, hkfix⟩ := kh_mem_K.mp hk
    by_contra hkx
    have hoddord : Odd (orderOf k) :=
      kh_odd_of_dvd hKodd (Subgroup.orderOf_dvd_natCard K hk)
    have hk2x : k (k x) ≠ x := by
      intro h2
      obtain ⟨j, hj⟩ := hoddord
      have hpow : ∀ j, (k ^ (2 * j)) x = x ∧ (k ^ (2 * j + 1)) x = k x := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          constructor
          · have h22 : 2 * (j + 1) = 2 + 2 * j := by ring
            rw [h22, pow_add, Equiv.Perm.mul_apply, ih.1, pow_two,
              Equiv.Perm.mul_apply]
            exact h2
          · have h22 : 2 * (j + 1) + 1 = 2 + (2 * j + 1) := by ring
            rw [h22, pow_add, Equiv.Perm.mul_apply, ih.2, pow_two,
              Equiv.Perm.mul_apply]
            exact congrArg k h2
      have h1 : (k ^ orderOf k) x = x := by
        rw [pow_orderOf_eq_one]; rfl
      rw [hj, (hpow j).2] at h1
      exact hkx h1
    have hkx2 : k x ≠ k (k x) := fun h => hkx (k.injective h).symm
    have hx2 : x ≠ k (k x) := fun h => hk2x h.symm
    have hkxS : k x ∉ S := fun h => hkx2 (hkfix (k x) h).symm
    have hk2xS : k (k x) ∉ S := fun h =>
      hkx (k.injective (k.injective (hkfix _ h)))
    have hcomm_apply : ∀ z, E (k z) = k (E z) := by
      intro z
      have h2 := happly hcomm z
      rwa [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h2
    have hEkx : E (k x) = k x := by rw [hcomm_apply, hEx]
    have hEk2x : E (k (k x)) = k (k x) := by rw [hcomm_apply, hEkx]
    -- p、q ∈ W（否则 v 固定 p，与 v p = q ≠ p 矛盾）
    have hpW : p = a ∨ p = b ∨ p = c ∨ p = d := by
      by_contra h
      push Not at h
      have hfix := hvfix p hpS h.1 h.2.1 h.2.2.1 h.2.2.2
      rw [hvp] at hfix
      exact hpq hfix.symm
    have hqW : q = a ∨ q = b ∨ q = c ∨ q = d := by
      by_contra h
      push Not at h
      have hfix := hvfix q hqS h.1 h.2.1 h.2.2.1 h.2.2.2
      rw [hvq] at hfix
      exact hpq hfix
    set A : Finset β := insert x (insert (k x) (insert (k (k x))
      (insert p (insert q (S \ {a, b, c, d}))))) with hAdef
    have hSWcard : (S \ {a, b, c, d}).card = n - 5 := by
      rw [Finset.card_sdiff_of_subset hWS, hS, hWcard]
      omega
    have hpnot : p ∉ S \ {a, b, c, d} := by
      intro h
      have h2 := (Finset.mem_sdiff.mp h).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
      rcases hpW with rfl | rfl | rfl | rfl
      · exact h2.1 rfl
      · exact h2.2.1 rfl
      · exact h2.2.2.1 rfl
      · exact h2.2.2.2 rfl
    have hqnot : q ∉ S \ {a, b, c, d} := by
      intro h
      have h2 := (Finset.mem_sdiff.mp h).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
      rcases hqW with rfl | rfl | rfl | rfl
      · exact h2.1 rfl
      · exact h2.2.1 rfl
      · exact h2.2.2.1 rfl
      · exact h2.2.2.2 rfl
    have hAcard : A.card = n := by
      rw [hAdef,
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, not_or]
          exact ⟨Ne.symm hkx, hx2, by rintro rfl; exact hx hpS,
            by rintro rfl; exact hx hqS,
            fun h => hx (Finset.mem_sdiff.mp h).1⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hkx2, by rintro rfl; exact hkxS hpS,
            by rintro rfl; exact hkxS hqS,
            fun h => hkxS (Finset.mem_sdiff.mp h).1⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, not_or]
          exact ⟨by rintro rfl; exact hk2xS hpS,
            by rintro rfl; exact hk2xS hqS,
            fun h => hk2xS (Finset.mem_sdiff.mp h).1⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hpq, hpnot⟩),
        Finset.card_insert_of_notMem hqnot, hSWcard]
      omega
    obtain ⟨t, htinj, htmem, htsurj⟩ := kh_enum hAcard
    obtain ⟨ip, hip⟩ := htsurj p (by simp [hAdef])
    obtain ⟨iq, hiq⟩ := htsurj q (by simp [hAdef])
    refine kh_swap_contra hEAut htinj (i := ip) (j := iq) ?_ ?_ ?_ ?_
    · intro h
      exact hpq (by rw [← hip, ← hiq, h])
    · rw [hip, hiq, hEv p hpS, hvp]
    · rw [hiq, hip, hEv q hqS, hvq]
    · intro i hi1 hi2
      have hmem := htmem i
      rw [hAdef] at hmem
      simp only [Finset.mem_insert, Finset.mem_sdiff] at hmem
      rcases hmem with h | h | h | h | h | ⟨hS', hW'⟩
      · rw [h]; exact hEx
      · rw [h]; exact hEkx
      · rw [h]; exact hEk2x
      · exact absurd (htinj (by rw [h, hip])) hi1
      · exact absurd (htinj (by rw [h, hiq])) hi2
      · rw [hEv _ hS']
        refine hvfix _ hS' ?_ ?_ ?_ ?_ <;>
          · intro hEq
            apply hW'
            rw [hEq]; simp
  -- 第 6 步：τ ∈ K 由中心化子生成，每个生成元固定 x，与 τ x = y 矛盾
  have hgenfix : ∀ z ∈ {z : Perm β | z ∈ K ∧
      (E₁ * z = z * E₁ ∨ E₂ * z = z * E₂ ∨
        (E₁ * E₂) * z = z * (E₁ * E₂))}, z x = x := by
    intro z hz
    obtain ⟨hzK, hzcomm⟩ := hz
    rcases hzcomm with h | h | h
    · exact hcentral hE₁Aut hE₁x hE₁val haS hbS hab he₁a he₁b
        (fun w _ h1 h2 h3 h4 => he₁fix w h1 h2 h3 h4) z hzK h
    · exact hcentral hE₂Aut hE₂x hE₂val haS hcS hac he₂a he₂c
        (fun w _ h1 h2 h3 h4 => he₂fix w h1 h2 h3 h4) z hzK h
    · refine hcentral (E := E₁ * E₂) (v := e₁ * e₂) (p := a) (q := d)
        (aut_mul hE₁Aut hE₂Aut) ?_ ?_ haS hdS had ?_ ?_ ?_
        z hzK h
      · rw [Equiv.Perm.mul_apply, hE₂x, hE₁x]
      · intro w hw
        rw [Equiv.Perm.mul_apply, hE₂val w hw,
          hE₁val _ (hVpresS e₂ he₂V w hw), Equiv.Perm.mul_apply]
        rfl
      · rw [Equiv.Perm.mul_apply, he₂a, he₁c]
      · rw [Equiv.Perm.mul_apply, he₂d, he₁b]
      · intro w _ h1 h2 h3 h4
        rw [Equiv.Perm.mul_apply, he₂fix w h1 h2 h3 h4,
          he₁fix w h1 h2 h3 h4]
  have hτmem := coprime_generate K hKodd hE₁sq hE₂sq hEcomm
    (hnorm hE₁Aut hE₁x hE₁S hE₁sq) (hnorm hE₂Aut hE₂x hE₂S hE₂sq) hτK
  have hτfixx : τ x = x := by
    have hclosure : ∀ z ∈ Subgroup.closure {z : Perm β | z ∈ K ∧
        (E₁ * z = z * E₁ ∨ E₂ * z = z * E₂ ∨
          (E₁ * E₂) * z = z * (E₁ * E₂))}, z x = x := by
      intro z hz
      induction hz using Subgroup.closure_induction with
      | mem z hz => exact hgenfix z hz
      | one => rfl
      | mul u w _ _ hu hw => rw [Equiv.Perm.mul_apply, hw, hu]
      | inv u _ hu =>
        apply u.injective
        show u (u⁻¹ x) = u x
        rw [hu]
        exact Equiv.apply_symm_apply u x
    exact hclosure τ hτmem
  rw [hτx] at hτfixx
  exact hxy hτfixx.symm

end Kh
