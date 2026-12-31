/-
小题狂做 adjacent-math/complete-mappings §3（有限格）形式化。

原文：PrimeSquareOrthogonalityAndRings.md §3。陈述：非空有限格上 meet 与 join 的
同时 complete mapping 只有恒等。原文路线：θ(x) = x ∧ α(x) 为置换且 θ(x) ≤ x，
沿线性扩张取整数秩求和，双射使两和相等，故逐项等号，θ = id，即 x ≤ α(x)；
再对 α 重复得 α = id。

本文件按此路线形式化，并指出更强事实：join 条件冗余，仅 meet 一侧
（α 双射且 x ↦ x ⊓ α x 双射）已迫使 α = id。秩取下集基数
rank x = #{y | y ≤ x}，是线性扩张秩的一个具体实现（严格单调）。
有限性以 Fintype 编码（参数有现成实例，如 Fin n、Bool）；
非空假设不需要。未做：§1 正交结合运算计数、§2 有限交换环分类。
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

namespace Cm

section Core

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableLE α]

/-- 秩：下集基数。x ≤ y 时单调，x < y 时严格。 -/
def rank (x : α) : ℕ := (univ.filter (· ≤ x)).card

theorem rank_mono {x y : α} (h : x ≤ y) : rank x ≤ rank y :=
  card_le_card fun z hz ↦ mem_filter.2 ⟨mem_univ z, (mem_filter.1 hz).2.trans h⟩

theorem rank_strictMono : StrictMono (rank : α → ℕ) := fun x y h ↦
  card_lt_card ⟨fun _ hz ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.trans h.le⟩,
    fun hs ↦ h.not_ge (mem_filter.1 (hs (mem_filter.2 ⟨mem_univ _, le_refl y⟩))).2⟩

/-- 核心引理（原文秩求和步）：有限偏序上双射 f 若逐点 f x ≤ x，则 f = id。
两和因双射相等，逐项不等式必逐项取等，秩严格单调迫使 f x = x。 -/
theorem eq_id_of_bijective_le {f : α → α} (hf : Function.Bijective f)
    (h : ∀ x, f x ≤ x) : f = id := by
  have hs : ∑ x, rank (f x) = ∑ x, rank x :=
    Fintype.sum_bijective f hf _ _ fun _ ↦ rfl
  have he := (Finset.sum_eq_sum_iff_of_le fun x _ ↦ rank_mono (h x)).1 hs
  funext x
  by_contra hx
  exact absurd (he x (mem_univ x))
    (ne_of_lt (rank_strictMono (lt_of_le_of_ne (h x) hx)))

/-- 对偶步：双射 f 若逐点 x ≤ f x，则 f = id（对 f⁻¹ 用核心引理）。 -/
theorem eq_id_of_bijective_ge {f : α → α} (hf : Function.Bijective f)
    (h : ∀ x, x ≤ f x) : f = id := by
  have hi : ⇑(Equiv.ofBijective f hf).symm = id := by
    apply eq_id_of_bijective_le (Equiv.bijective _)
    intro y
    obtain ⟨x, rfl⟩ := hf.2 y
    simpa using h x
  funext x
  have hx : x = f x := by simpa using congrFun hi (f x)
  exact hx.symm

end Core

section Meet

variable {α : Type*} [SemilatticeInf α] [Fintype α] [DecidableLE α]

/-- §3 主定理（加强版）：有限格上 α 双射且 meet 映射 x ↦ x ⊓ α x 双射，
则 α = id。join 一侧条件不需要。 -/
theorem eq_id_of_meet_bijective {a : α → α} (ha : Function.Bijective a)
    (hm : Function.Bijective fun x ↦ x ⊓ a x) : a = id := by
  have hθ : (fun x ↦ x ⊓ a x) = id :=
    eq_id_of_bijective_le hm fun _ ↦ inf_le_left
  apply eq_id_of_bijective_ge ha
  intro x
  have hx : x ⊓ a x = x := congrFun hθ x
  exact (le_of_eq hx.symm).trans inf_le_right

end Meet

section Lattice

variable {α : Type*} [Lattice α] [Fintype α] [DecidableLE α]

/-- 原文陈述：meet 与 join 同时 complete 的 α 只有恒等。 -/
theorem eq_id_of_meet_join_bijective {a : α → α}
    (ha : Function.Bijective a)
    (hm : Function.Bijective fun x ↦ x ⊓ a x)
    (_hj : Function.Bijective fun x ↦ x ⊔ a x) : a = id :=
  eq_id_of_meet_bijective ha hm

/-- 恒等确实同时 complete：两映射均为 id。 -/
theorem id_meet_join_bijective :
    Function.Bijective (id : α → α) ∧
    Function.Bijective (fun x : α ↦ x ⊓ id x) ∧
    Function.Bijective (fun x : α ↦ x ⊔ id x) :=
  ⟨Function.bijective_id,
   by rw [show (fun x : α ↦ x ⊓ id x) = id from funext fun x ↦ by simp]
      exact Function.bijective_id,
   by rw [show (fun x : α ↦ x ⊔ id x) = id from funext fun x ↦ by simp]
      exact Function.bijective_id⟩

end Lattice

end Cm
