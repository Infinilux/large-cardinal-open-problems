/-
ILTO 二色数主定理（adjacent-math/ilto-dichromatic-growth 原文 Theorem）：
z 为 0 步个数，k=⌊z/2⌋，r=z-2k，则
  ⌈2^z/√(3·2^z-2)⌉ ≤ vecχ(G_t) ≤ 2^r(2^{k+1}-1)·vecχ(G₀)，
特别地 vecχ(G_t)=Θ_{G₀}(2^{z/2})，对所有生成词一致。
原文末段的概率后果（大数定律/期望）依赖未在原文中形式定义的概率模型，
不在本形式化范围内；定理与 Θ 结论完整形式化。
-/
import IltoUpper
import IltoLower
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Ilto

/-- 原文主定理的双侧界。 -/
theorem ilto_dichromatic_bounds (G : OGraph) [Nonempty G.V]
    {t : ℕ} (s : Fin t → Bool) :
    Nat.ceil ((2 ^ (zeroSet s).card : ℝ)
        / Real.sqrt (3 * 2 ^ (zeroSet s).card - 2))
      ≤ dichromatic (iltoGraph s G)
    ∧ dichromatic (iltoGraph s G)
      ≤ 2 ^ ((zeroSet s).card - 2 * ((zeroSet s).card / 2))
        * (2 ^ ((zeroSet s).card / 2 + 1) - 1) * dichromatic G :=
  ⟨ceil_le_dichromatic_ilto s G, dichromatic_ilto_le s G⟩

/-- Θ 结论：存在只依赖 G₀ 的常数 C₁,C₂>0，
对一切生成词 C₁·2^{z/2} ≤ vecχ(G_t) ≤ C₂·2^{z/2}。 -/
theorem ilto_dichromatic_theta (G : OGraph) [Nonempty G.V] :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {t : ℕ} (s : Fin t → Bool),
      C₁ * (2 : ℝ) ^ (((zeroSet s).card : ℝ) / 2)
        ≤ dichromatic (iltoGraph s G)
      ∧ (dichromatic (iltoGraph s G) : ℝ)
        ≤ C₂ * (2 : ℝ) ^ (((zeroSet s).card : ℝ) / 2) := by
  refine ⟨1 / Real.sqrt 3,
    dichromatic G * (2 : ℝ) ^ ((3 : ℝ) / 2), by positivity, ?_, ?_⟩
  · have hχ : 0 < dichromatic G := dichromatic_pos G
    exact mul_pos (by exact_mod_cast hχ)
      (Real.rpow_pos_of_pos (by norm_num) _)
  · intro t s
    set z := (zeroSet s).card with hzdef
    set k := z / 2 with hkdef
    set r := z - 2 * k with hrdef
    have hz : z = 2 * k + r := by omega
    have hr : r ≤ 1 := by omega
    obtain ⟨hlower, hupper⟩ := ilto_dichromatic_bounds G s
    have hpow_pos : (0 : ℝ) < 2 ^ z := by positivity
    have hpow_ge_one : (1 : ℝ) ≤ 2 ^ z := by
      have h : 1 ≤ 2 ^ z := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast h
    constructor
    · -- 下界：χ ≥ 2^z/√(3·2^z-2) ≥ (1/√3)·2^{z/2}
      have hceil : (2 ^ z : ℝ) / Real.sqrt (3 * 2 ^ z - 2)
          ≤ dichromatic (iltoGraph s G) := by
        calc (2 ^ z : ℝ) / Real.sqrt (3 * 2 ^ z - 2)
            ≤ Nat.ceil ((2 ^ z : ℝ) / Real.sqrt (3 * 2 ^ z - 2)) :=
              Nat.le_ceil _
          _ ≤ dichromatic (iltoGraph s G) := by exact_mod_cast hlower
      refine le_trans ?_ hceil
      have hsqrt_pos : 0 < Real.sqrt (3 * (2 : ℝ) ^ z - 2) := by
        apply Real.sqrt_pos.mpr
        have h : (1 : ℝ) ≤ 2 ^ z := hpow_ge_one
        nlinarith
      have hden : Real.sqrt (3 * (2 : ℝ) ^ z - 2)
          ≤ Real.sqrt (3 * (2 : ℝ) ^ z) := by
        apply Real.sqrt_le_sqrt
        linarith
      have hdiv : (2 : ℝ) ^ z / Real.sqrt (3 * (2 : ℝ) ^ z)
          ≤ (2 : ℝ) ^ z / Real.sqrt (3 * (2 : ℝ) ^ z - 2) :=
        div_le_div_of_nonneg_left (le_of_lt hpow_pos) hsqrt_pos hden
      refine le_trans ?_ hdiv
      have hsqrt_eq : Real.sqrt (3 * (2 : ℝ) ^ z)
          = Real.sqrt 3 * (2 : ℝ) ^ ((z : ℝ) / 2) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) z,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      rw [hsqrt_eq]
      have hsplit : (2 : ℝ) ^ z
          = (2 : ℝ) ^ ((z : ℝ) / 2) * (2 : ℝ) ^ ((z : ℝ) / 2) := by
        conv_lhs =>
          rw [← Real.rpow_natCast (2 : ℝ) z,
            show (z : ℝ) = (z : ℝ) / 2 + (z : ℝ) / 2 by ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      rw [hsplit]
      have hne : (2 : ℝ) ^ ((z : ℝ) / 2) ≠ 0 := by positivity
      have heq : ((2 : ℝ) ^ ((z : ℝ) / 2) * (2 : ℝ) ^ ((z : ℝ) / 2))
            / (Real.sqrt 3 * (2 : ℝ) ^ ((z : ℝ) / 2))
          = (1 / Real.sqrt 3) * (2 : ℝ) ^ ((z : ℝ) / 2) := by
        rw [mul_div_mul_right _ _ hne]
        ring
      rw [heq]
    · -- 上界：χ ≤ 2^r(2^{k+1}-1)χ₀ ≤ χ₀·2^{3/2}·2^{z/2}
      have hB : 2 ^ r * (2 ^ (k + 1) - 1) ≤ 2 ^ (k + r + 1) := by
        calc 2 ^ r * (2 ^ (k + 1) - 1) ≤ 2 ^ r * 2 ^ (k + 1) :=
              Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ = 2 ^ (k + r + 1) := by
              rw [← pow_add]
              congr 1
              omega
      have hχle : (dichromatic (iltoGraph s G) : ℝ)
          ≤ dichromatic G * (2 : ℝ) ^ (k + r + 1) := by
        have h1 : dichromatic (iltoGraph s G)
            ≤ dichromatic G * 2 ^ (k + r + 1) := by
          calc dichromatic (iltoGraph s G)
              ≤ 2 ^ r * (2 ^ (k + 1) - 1) * dichromatic G := hupper
            _ ≤ 2 ^ (k + r + 1) * dichromatic G :=
                Nat.mul_le_mul_right _ hB
            _ = dichromatic G * 2 ^ (k + r + 1) := Nat.mul_comm _ _
        exact_mod_cast h1
      refine le_trans hχle ?_
      have hexp : ((k + r + 1 : ℕ) : ℝ) ≤ (z : ℝ) / 2 + 3 / 2 := by
        have hz' : (z : ℝ) = 2 * k + r := by exact_mod_cast hz
        have hr' : (r : ℝ) ≤ 1 := by exact_mod_cast hr
        push_cast
        linarith
      have hpow_le : (2 : ℝ) ^ (k + r + 1)
          ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ ((z : ℝ) / 2) := by
        rw [← Real.rpow_natCast (2 : ℝ) (k + r + 1),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith [hexp]
      calc (dichromatic G : ℝ) * (2 : ℝ) ^ (k + r + 1)
          ≤ dichromatic G
            * ((2 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ ((z : ℝ) / 2)) := by
            apply mul_le_mul_of_nonneg_left hpow_le
            positivity
        _ = (dichromatic G * (2 : ℝ) ^ ((3 : ℝ) / 2))
            * (2 : ℝ) ^ ((z : ℝ) / 2) := by ring

end Ilto
