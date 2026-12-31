/-
原文 §5 后半与定理 2、3（adjacent-math/ball-covering-banach 整题
形式化之四）：`n ≥ 3` 时范一互补超平面使球覆盖数增加 `n - 2`，
为 `n` 维真子空间的最大可能增量且任意大；固定环境维数 `d ≥ 4`
时最大增量为 `d - 3`、由范一互补超平面达到，环境维数 `≤ 3` 时
无增量，最小例子维数 `4/3`、球数 `5/6`。无 sorry、无自定义公理。
-/
import MathlibEnv.BcConstruct
import MathlibEnv.BcLinfty

namespace Bc

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- `b(ℓ∞ⁿ) = 2n`（原文 §5，复用仓库已有形式化）。 -/
lemma bc_b_linfty (n : ℕ) :
    bc_b (PiLp ⊤ (fun _ : Fin n => ℝ)) = 2 * n := by
  obtain ⟨ι, hι, c, r, hcard, h0, hcov⟩ :=
    BallCoveringBanach.exists_cover_card_eq (n := n)
  apply le_antisymm
  · exact bc_b_le_of_cover ⟨ι, hι, c, r, hcard, h0, hcov⟩
  · apply bc_le_b_of_forall ⟨2 * n, ⟨ι, hι, c, r, hcard, h0, hcov⟩⟩
    intro m hm
    obtain ⟨ι', hι', c', r', hcard', h0', hcov'⟩ := hm
    rw [← hcard']
    exact BallCoveringBanach.two_mul_le_card_of_cover c' r' h0' hcov'

lemma bc_finrank_linfty (n : ℕ) :
    Module.finrank ℝ (PiLp ⊤ (fun _ : Fin n => ℝ)) = n := by
  rw [(WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).finrank_eq,
    Module.finrank_fintype_fun_eq_card]
  simp

/-- 原文定理 2 的达到部分：`n ≥ 3` 时存在 `n+1` 维空间与范一互补
超平面 `ℓ∞ⁿ`，球覆盖数分别为 `n+2` 与 `2n`，增量 `n-2`。 -/
lemma bc_theorem2_attain (n : ℕ) (hn3 : 3 ≤ n) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : FiniteDimensional ℝ X),
      Module.finrank ℝ X = n + 1 ∧
      ∃ (e : (PiLp ⊤ (fun _ : Fin n => ℝ)) →ₗᵢ[ℝ] X)
        (p : X →L[ℝ] (PiLp ⊤ (fun _ : Fin n => ℝ))),
        (∀ y, p (e y) = y) ∧ ‖p‖ ≤ 1 ∧
        bc_b (PiLp ⊤ (fun _ : Fin n => ℝ)) = 2 * n ∧
        bc_b X = n + 2 ∧
        (bc_b (PiLp ⊤ (fun _ : Fin n => ℝ)) : ℤ) - bc_b X = n - 2 := by
  obtain ⟨X, hX1, hX2, hX3, hfin, e, p, hpe, hp, hb⟩ :=
    bc_theorem1 (Y := PiLp ⊤ (fun _ : Fin n => ℝ)) n (bc_finrank_linfty n)
  refine ⟨X, hX1, hX2, hX3, hfin, e, p, hpe, hp, bc_b_linfty n, hb, ?_⟩
  rw [bc_b_linfty, hb]
  have : (2 * n : ℕ) = 2 * n := rfl
  omega

/-- 原文定理 2 的最优部分：`n` 维真子空间的增量至多 `n - 2`。 -/
lemma bc_theorem2_optimal {n : ℕ} (Y : Submodule ℝ X)
    (hY : Module.finrank ℝ Y = n)
    (hX : n + 1 ≤ Module.finrank ℝ X) :
    (bc_b Y : ℤ) - bc_b X ≤ n - 2 := by
  have h1 : bc_b Y ≤ 2 * n := by
    have h := bc_b_le_two_mul (X := Y)
    rwa [hY] at h
  have h2 : n + 2 ≤ bc_b X := by
    have h := bc_succ_le_b (X := X) (by omega)
    omega
  omega

/-- 原文定理 3 的上界：环境维数 `d` 中真子空间增量至多 `d - 3`。 -/
lemma bc_theorem3_upper {d : ℕ} (hd : Module.finrank ℝ X = d)
    (Y : Submodule ℝ X) (hY : Y ≠ ⊤) :
    (bc_b Y : ℤ) - bc_b X ≤ d - 3 := by
  have hfinY : Module.finrank ℝ Y < d := by
    have h := Submodule.finrank_lt hY
    rwa [hd] at h
  have h1 : bc_b Y ≤ 2 * (d - 1) := by
    have h := bc_b_le_two_mul (X := Y)
    omega
  have h2 : d + 1 ≤ bc_b X ∨ d = 0 := by
    by_cases hd0 : d = 0
    · exact Or.inr hd0
    · left
      have h := bc_succ_le_b (X := X) (by rw [hd]; omega)
      rwa [hd] at h
  omega

/-- 原文定理 3：环境维数 `≤ 3` 时子空间球覆盖数不超过环境空间。 -/
lemma bc_theorem3_no_increase {d : ℕ} (hd : Module.finrank ℝ X = d)
    (hd3 : d ≤ 3) (Y : Submodule ℝ X) :
    bc_b Y ≤ bc_b X := by
  by_cases hY : Y = ⊤
  · subst hY
    have hE : (↥(⊤ : Submodule ℝ X)) ≃ₗᵢ[ℝ] X :=
      { Submodule.topEquiv with
        norm_map' := fun x => rfl }
    rw [bc_b_congr hE]
  · have hfinY : Module.finrank ℝ Y < d := by
      have h := Submodule.finrank_lt hY
      rwa [hd] at h
    have h1 : bc_b Y ≤ 2 * Module.finrank ℝ Y := bc_b_le_two_mul
    by_cases hd0 : d = 0
    · omega
    · have h2 : d + 1 ≤ bc_b X := by
        have h := bc_succ_le_b (X := X) (by rw [hd]; omega)
        rwa [hd] at h
      omega

/-- 原文定理 3 的达到部分：`d ≥ 4` 时增量 `d - 3` 由范一互补
超平面达到。 -/
lemma bc_theorem3_attain (d : ℕ) (hd4 : 4 ≤ d) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : FiniteDimensional ℝ X) (Y : Submodule ℝ X),
      Module.finrank ℝ X = d ∧ Module.finrank ℝ Y = d - 1 ∧
      (∃ (e : (PiLp ⊤ (fun _ : Fin (d - 1) => ℝ)) →ₗᵢ[ℝ] X)
        (p : X →L[ℝ] (PiLp ⊤ (fun _ : Fin (d - 1) => ℝ))),
        (∀ y, p (e y) = y) ∧ ‖p‖ ≤ 1 ∧
        Y = LinearMap.range e.toLinearMap) ∧
      (bc_b Y : ℤ) - bc_b X = d - 3 := by
  obtain ⟨X, hX1, hX2, hX3, hfin, e, p, hpe, hp, hbY, hbX, hdiff⟩ :=
    bc_theorem2_attain (d - 1) (by omega)
  refine ⟨X, hX1, hX2, hX3, LinearMap.range e.toLinearMap, by omega, ?_,
    ⟨e, p, hpe, hp, rfl⟩, ?_⟩
  · have h := LinearMap.finrank_range_of_inj (f := e.toLinearMap)
      e.injective
    rw [bc_finrank_linfty] at h
    rw [h]
  · have hE : (PiLp ⊤ (fun _ : Fin (d - 1) => ℝ)) ≃ₗᵢ[ℝ]
        ↥(LinearMap.range e.toLinearMap) :=
      LinearIsometryEquiv.ofSurjective
        { toLinearMap := e.toLinearMap.codRestrict
            (LinearMap.range e.toLinearMap) (fun y => ⟨y, rfl⟩)
          norm_map' := fun y => e.norm_map y }
        (by
          rintro ⟨x, y, rfl⟩
          exact ⟨y, Subtype.ext rfl⟩)
    have hb : bc_b ↥(LinearMap.range e.toLinearMap) = 2 * (d - 1) := by
      rw [← bc_b_congr hE, bc_b_linfty]
    rw [hb]
    have hbX' : bc_b X = d + 1 := by omega
    rw [hbX']
    omega

/-- 原文定理 3 的最小例子：维数 `4/3`，球数 `5/6`。 -/
lemma bc_theorem3_minimal :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : FiniteDimensional ℝ X) (Y : Submodule ℝ X),
      Module.finrank ℝ X = 4 ∧ Module.finrank ℝ Y = 3 ∧
      bc_b X = 5 ∧ bc_b Y = 6 := by
  obtain ⟨X, hX1, hX2, hX3, Y, hfinX, hfinY, -, hdiff⟩ :=
    bc_theorem3_attain 4 (by norm_num)
  refine ⟨X, hX1, hX2, hX3, Y, hfinX, hfinY, ?_, ?_⟩
  · have h1 : 5 ≤ bc_b X := by
      have h := bc_succ_le_b (X := X) (by rw [hfinX]; norm_num)
      rwa [hfinX] at h
    have h2 : bc_b Y ≤ 6 := by
      have h := bc_b_le_two_mul (X := Y)
      rwa [hfinY] at h
    omega
  · have h1 : 5 ≤ bc_b X := by
      have h := bc_succ_le_b (X := X) (by rw [hfinX]; norm_num)
      rwa [hfinX] at h
    have h2 : bc_b Y ≤ 6 := by
      have h := bc_b_le_two_mul (X := Y)
      rwa [hfinY] at h
    omega

end Bc
