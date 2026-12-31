import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# 普通 Ramsey 模型中的坏 rainbow 染色：仿射线补对配对

形式化范围：原文 `PaperProof.md`「The bad rainbow and the ordinary triple coloring」
一段的组合核心。`F` 为四元域（原文 GF(4)，这里只用 `Fintype.card F = 4`，
特征与具体结构不用），`U` 为 `F` 上的向量空间。过相异两点的仿射线恰有四点，
无序对 `e` 与其在线上的补对 `orn_comp F e` 配对成无不动点对合；染色
`orn_color F e = {e, orn_comp F e}` 的纤维恰为 `{e, orn_comp F e}`（2-bounded）；
含整条仿射线的集合含一对同色相异对，故不是 rainbow。

未做：两类置换模型、双传递像与普通 Ramsey 原理、内部无限集含仿射子空间、
三元组染色、Pincus 转移到纯 ZF。ZF 内部的「无限」与对称性不在此验证。
-/

namespace Orn

variable (F : Type*) {U : Type*} [Field F] [Fintype F] [AddCommGroup U] [Module F U] [DecidableEq U]

/-- 过 `a, b` 的仿射线 `{a + t • (b - a) | t ∈ F}`。 -/
def orn_line (a b : U) : Finset U :=
  Finset.univ.image fun t : F => a + t • (b - a)

/-- 对 `e` 的线包：`e` 中各点对确定的仿射线之并；`e` 为二元集时即过两点的线。 -/
def orn_hull (e : Finset U) : Finset U :=
  e.biUnion fun a => e.biUnion fun b => orn_line F a b

/-- 补对：线包去掉 `e` 本身。 -/
def orn_comp (e : Finset U) : Finset U :=
  orn_hull F e \ e

/-- 原文染色：边 `e` 染为无序对 `{e, 补对}`。 -/
def orn_color (e : Finset U) : Finset (Finset U) :=
  {e, orn_comp F e}

theorem orn_mem_line {a b x : U} :
    x ∈ orn_line F a b ↔ ∃ t : F, a + t • (b - a) = x := by
  simp [orn_line]

theorem orn_line_self (a : U) : orn_line F a a = {a} := by
  ext x
  simp only [Finset.mem_singleton]
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := (orn_mem_line F).mp hx
    simpa using ht.symm
  · intro hx
    rw [hx]
    exact (orn_mem_line F).mpr ⟨0, by simp⟩

theorem orn_mem_line_left (a b : U) : a ∈ orn_line F a b :=
  (orn_mem_line F).mpr ⟨0, by simp⟩

theorem orn_mem_line_right (a b : U) : b ∈ orn_line F a b :=
  (orn_mem_line F).mpr ⟨1, by simp⟩

/-- 相异两点的仿射线恰有四点：参数化 `t ↦ a + t • (b - a)` 单射。 -/
theorem orn_line_card (hF : Fintype.card F = 4) {a b : U} (h : a ≠ b) :
    (orn_line F a b).card = 4 := by
  have hinj : Function.Injective fun t : F => a + t • (b - a) := by
    intro s t hst
    have h1 : s • (b - a) = t • (b - a) := add_left_cancel hst
    have h2 : (s - t) • (b - a) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact sub_eq_zero.mp h3
    · exact absurd (sub_eq_zero.mp h3) (Ne.symm h)
  rw [orn_line, Finset.card_image_of_injective _ hinj, Finset.card_univ, hF]

/-- 线上相异两点确定的仿射线就是原线：补对与原对共线。 -/
theorem orn_line_eq_of_mem {a b c d : U}
    (hc : c ∈ orn_line F a b) (hd : d ∈ orn_line F a b) (hcd : c ≠ d) :
    orn_line F c d = orn_line F a b := by
  obtain ⟨s, rfl⟩ := (orn_mem_line F).mp hc
  obtain ⟨t, rfl⟩ := (orn_mem_line F).mp hd
  have hst : s ≠ t := fun h => hcd (by rw [h])
  have hts : t - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hst)
  ext x
  constructor
  · intro hx
    obtain ⟨v, rfl⟩ := (orn_mem_line F).mp hx
    refine (orn_mem_line F).mpr ⟨s + v * (t - s), ?_⟩
    module
  · intro hx
    obtain ⟨u, rfl⟩ := (orn_mem_line F).mp hx
    refine (orn_mem_line F).mpr ⟨(u - s) / (t - s), ?_⟩
    rw [show a + t • (b - a) - (a + s • (b - a)) = (t - s) • (b - a) by module,
      smul_smul, div_mul_cancel₀ _ hts]
    module

/-- 二元集的线包即过两点的仿射线。 -/
theorem orn_hull_pair {a b : U} (h : a ≠ b) :
    orn_hull F {a, b} = orn_line F a b := by
  apply Finset.Subset.antisymm
  · intro x hx
    simp only [orn_hull, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton] at hx
    obtain ⟨p, hp, q, hq, hx⟩ := hx
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · rw [orn_line_self] at hx
      rw [Finset.mem_singleton] at hx
      rw [hx]; exact orn_mem_line_left F _ _
    · exact hx
    · rwa [orn_line_eq_of_mem F (orn_mem_line_right F _ _) (orn_mem_line_left F _ _)
        (Ne.symm h)] at hx
    · rw [orn_line_self] at hx
      rw [Finset.mem_singleton] at hx
      rw [hx]; exact orn_mem_line_right F _ _
  · intro x hx
    exact Finset.mem_biUnion.mpr ⟨a, by simp,
      Finset.mem_biUnion.mpr ⟨b, by simp, hx⟩⟩

/-- 补对配对：补对仍为二元集、与原对不同、补两次回到原对，且线包不变。
即无序对集上的无不动点对合。 -/
theorem orn_comp_spec (hF : Fintype.card F = 4) {e : Finset U} (he : e.card = 2) :
    (orn_comp F e).card = 2 ∧ orn_comp F e ≠ e ∧ orn_comp F (orn_comp F e) = e ∧
      orn_hull F (orn_comp F e) = orn_hull F e := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he
  have hhull : orn_hull F {a, b} = orn_line F a b := orn_hull_pair F hab
  have hsub : ({a, b} : Finset U) ⊆ orn_line F a b :=
    Finset.insert_subset (orn_mem_line_left F a b)
      (Finset.singleton_subset_iff.mpr (orn_mem_line_right F a b))
  have hcomp : orn_comp F {a, b} = orn_line F a b \ {a, b} := by
    rw [orn_comp, hhull]
  have hcard : (orn_comp F {a, b}).card = 2 := by
    rw [hcomp, Finset.card_sdiff_of_subset hsub, orn_line_card F hF hab, Finset.card_pair hab]
  have hne : orn_comp F {a, b} ≠ {a, b} := by
    intro hcon
    have ha : a ∈ orn_comp F {a, b} := by rw [hcon]; exact Finset.mem_insert_self a {b}
    rw [hcomp] at ha
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_insert_self a {b})
  have hhull_comp : orn_hull F (orn_comp F {a, b}) = orn_hull F {a, b} := by
    obtain ⟨c, d, hcd, hcd_eq⟩ := Finset.card_eq_two.mp hcard
    have hsub_comp : orn_comp F {a, b} ⊆ orn_line F a b := by
      rw [hcomp]; exact Finset.sdiff_subset
    rw [hcd_eq, orn_hull_pair F hcd, hhull,
      orn_line_eq_of_mem F (hsub_comp (by rw [hcd_eq]; exact Finset.mem_insert_self c {d}))
        (hsub_comp (by rw [hcd_eq]; simp)) hcd]
  refine ⟨hcard, hne, ?_, hhull_comp⟩
  rw [orn_comp, hhull_comp, orn_comp]
  ext x
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨hx, hnot⟩
    by_contra hx'
    exact hnot ⟨hx, hx'⟩
  · intro hx
    exact ⟨by rw [hhull]; exact hsub hx, fun h => h.2 hx⟩

/-- 补对同色：`orn_color` 在补对配对下不变。 -/
theorem orn_color_comp (hF : Fintype.card F = 4) {e : Finset U} (he : e.card = 2) :
    orn_color F (orn_comp F e) = orn_color F e := by
  rw [orn_color, orn_color, (orn_comp_spec F hF he).2.2.1, Finset.pair_comm]

/-- 纤维恰有两元：与 `e` 同色的对只能是 `e` 或其补对（2-bounded）。 -/
theorem orn_color_fiber {e e' : Finset U} (h : orn_color F e' = orn_color F e) :
    e' = e ∨ e' = orn_comp F e := by
  have hmem : e' ∈ orn_color F e := by
    rw [← h]; simp [orn_color]
  simpa [orn_color] using hmem

/-- 含整条仿射线的集合不是 rainbow：线内含一对相异同色二元子集。 -/
theorem orn_not_rainbow_of_line (hF : Fintype.card F = 4) {Y : Set U} {a b : U}
    (hab : a ≠ b) (hY : ∀ x ∈ orn_line F a b, x ∈ Y) :
    ∃ e e' : Finset U, e.card = 2 ∧ e'.card = 2 ∧
      (∀ x ∈ e, x ∈ Y) ∧ (∀ x ∈ e', x ∈ Y) ∧ e ≠ e' ∧
      orn_color F e = orn_color F e' := by
  have he : ({a, b} : Finset U).card = 2 := Finset.card_pair hab
  obtain ⟨hcard, hne, -, -⟩ := orn_comp_spec F hF he
  refine ⟨{a, b}, orn_comp F {a, b}, he, hcard, ?_, ?_, Ne.symm hne,
    (orn_color_comp F hF he).symm⟩
  · intro x hx
    apply hY
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact orn_mem_line_left F _ _
    · exact orn_mem_line_right F _ _
  · intro x hx
    apply hY
    have hx' : x ∈ orn_hull F {a, b} := (Finset.mem_sdiff.mp hx).1
    rwa [orn_hull_pair F hab] at hx'

end Orn
