/- Hyttinen–Mazari-Armida–Paolini, Q4.19 的合并性质反例。
   对应 HyttinenMazariArmidaPaoliniPPModuleTameness.md §4。 -/
module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Linarith

open Function

namespace PP
universe u

/-- 一元正原始公式 ∃ y, p²y=px 在 ℤ-模上的语义。
交换群与 ℤ-模等价，加法同态自动 ℤ-线性。 -/
@[expose] public def pp_test (p : ℕ) {M : Type*} [AddCommGroup M] (x : M) : Prop :=
  ∃ y : M, (p * p) • y = p • x

/-- 关于该公式的强嵌入，恰为反映此公式的单射同态。 -/
@[expose] public def pp_strong (p : ℕ) {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (f : A →+ B) : Prop :=
  Injective f ∧ ∀ x, pp_test p (f x) ↔ pp_test p x

/-- 循环群 C_p 到 C_(qp) 的标准子群嵌入，送生成元到 q。 -/
@[expose] public def pp_inc (p q : ℕ) : ZMod p →+ ZMod (q * p) :=
  ZMod.lift p ⟨{
    toFun := fun z => (q : ZMod (q * p)) * (z : ZMod (q * p))
    map_zero' := by simp
    map_add' := fun a b => by push_cast; rw [mul_add]
  }, by
    change (q : ZMod (q * p)) * ((p : ℤ) : ZMod (q * p)) = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_self]⟩

private theorem pp_inc_inj (p q : ℕ) (hq : q ≠ 0) :
    Injective (pp_inc p q) := by
  unfold pp_inc
  rw [ZMod.lift_injective]
  intro m hm
  change (q : ZMod (q * p)) * (m : ZMod (q * p)) = 0 at hm
  rw [← Int.cast_natCast q, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_mul, mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hq)] at hm
  rwa [ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem pp_inc_one (p q : ℕ) :
    pp_inc p q 1 = q • (1 : ZMod (q * p)) := by
  unfold pp_inc
  rw [← Int.cast_one (R := ZMod p), ZMod.lift_coe]
  change (q : ZMod (q * p)) * (1 : ℤ) = q • (1 : ZMod (q * p))
  simp [nsmul_eq_mul]

-- 源循环群上 px=0，所以公式恒真；同态保持其见证 y=0。
private theorem pp_inc_strong (p q : ℕ) (hq : q ≠ 0) :
    pp_strong p (pp_inc p q) := by
  refine ⟨pp_inc_inj p q hq, fun x => ?_⟩
  have hx : p • x = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hf : p • pp_inc p q x = 0 := by rw [← map_nsmul, hx, map_zero]
  exact ⟨fun _ => ⟨0, by simp [hx]⟩, fun _ => ⟨0, by simp [hf]⟩⟩

-- C_(p²) 中生成元 1 不满足公式：左边恒零，右边非零。
private theorem pp_fail (p : ℕ) (hp : 1 < p) :
    ¬ pp_test p (1 : ZMod (p * p)) := by
  rintro ⟨y, h⟩
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, nsmul_eq_mul, mul_one] at h
  have hd := (ZMod.natCast_eq_zero_iff p (p * p)).mp h.symm
  have hle := Nat.le_of_dvd (by omega : 0 < p) hd
  nlinarith

/-- Q4.19 的反例：两个关于同一一元 pp 公式的强嵌入
C_p → C_(p²) 与 C_p → C_(p³) 在任何交换群中都不能强合并。
原文给出任意素数 p；实际上证明只需要 p>1。 -/
public theorem pp_no_amalgamation (p : ℕ) (hp : 1 < p) :
    pp_strong p (pp_inc p p) ∧ pp_strong p (pp_inc p (p * p)) ∧
    ∀ (M : Type u) [AddCommGroup M]
      (i : ZMod (p * p) →+ M) (j : ZMod ((p * p) * p) →+ M),
      pp_strong p i → pp_strong p j →
      i.comp (pp_inc p p) ≠ j.comp (pp_inc p (p * p)) := by
  refine ⟨pp_inc_strong p p (by omega), pp_inc_strong p (p * p)
    (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  intro M _ i j hi _ h
  have e := DFunLike.congr_fun h (1 : ZMod p)
  change i (pp_inc p p 1) = j (pp_inc p (p * p) 1) at e
  rw [pp_inc_one, pp_inc_one, map_nsmul, map_nsmul] at e
  exact pp_fail p hp ((hi.2 1).mp ⟨j 1, e.symm⟩)

end PP
