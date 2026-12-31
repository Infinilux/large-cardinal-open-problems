import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic

/-!
# 可测 Galvin 几乎包含：§1 圆柱转移

形式化范围：原文 §1 的 cylinder transfer（无 forcing 部分）。κ 抽象为任意类型 `ι`，
`U V` 为其上超滤子，Fubini 积 `H = U · V` 以超滤子单子的 `bind` 实现，
行支撑 `s(X) = {i | X_i ∈ V}`。几乎包含 `X ⊆* Y` 指 `#↥(X \ Y) < #ι`，
uniform 指成员基数不小于 `#ι`。证明内容：

* `mg_sup_mono`：`V` uniform 时 `s` 关于 `⊆*`/`⊆` 单调；
* `mg_sup_cyl`、`mg_sup_surjOn`：`s(B ×ˢ univ) = B`，故 `s` 把 `H` 满射到 `U`；
* `mg_gal_of_gal_star` / `mg_not_gal_star_of_not_gal`：`¬Gal(U, μ) ⟹ ¬Gal*(H, μ)`，
  圆柱族见证转移（原文取 `μ = κ`、`λ = 2^κ`，此处指标类型与 `μ` 任意）；
* `mg_fub_kcomplete`：`U V` 皆 κ-完备则 `H` κ-完备（先交支撑、再交纤维）；
* `mg_fub_uniform`：`V` uniform 则 `H` uniform。

未做：κ 正则时经双射 `κ × κ ≃ κ` 把小集理想搬到有界理想的结论；
Benhamou–Dobrinen Thm 6.7 的 Tukey 等价与夹逼；§2 对角线证明；
forcing 输入（Benhamou–Gitik）与等一致性强度结论。
-/

open Filter Cardinal

namespace Mg

variable {ι : Type} {U V : Ultrafilter ι}

/-- 行支撑 `s(X) = {i | X_i ∈ V}`，`X_i` 为第 `i` 行纤维。 -/
def mg_sup (V : Ultrafilter ι) (X : Set (ι × ι)) : Set ι :=
  {i | Prod.mk i ⁻¹' X ∈ V}

/-- Fubini 积 `H = U · V`：先按 `U` 选行、再按 `V` 选列。 -/
def mg_fub (U V : Ultrafilter ι) : Ultrafilter (ι × ι) :=
  U.bind fun i => V.map (Prod.mk i)

/-- `X ∈ H ⟺ s(X) ∈ U`，即原文的定义式。 -/
theorem mg_mem_fub {X : Set (ι × ι)} : X ∈ mg_fub U V ↔ mg_sup V X ∈ U :=
  Iff.rfl

/-- uniform：每个成员的基数都不小于 `#ι`。 -/
def mg_uniform {α : Type} (U : Ultrafilter α) (κ : Cardinal) : Prop :=
  ∀ A ∈ U, ¬ (#A < κ)

/-- 几乎包含：差集基数小于 `#ι`。 -/
def mg_sub_star (X Y : Set (ι × ι)) : Prop :=
  #↥(X \ Y) < #ι

/-- 圆柱的支撑恰为底：`s(B ×ˢ univ) = B`。 -/
theorem mg_sup_cyl (B : Set ι) : mg_sup V (B ×ˢ Set.univ) = B := by
  ext i
  by_cases h : i ∈ B
  · have : (Prod.mk i : ι → ι × ι) ⁻¹' (B ×ˢ Set.univ) = Set.univ := by
      ext j; simp [h]
    simp only [mg_sup, Set.mem_ofPred_eq, this, h, iff_true]
    exact univ_mem
  · have : (Prod.mk i : ι → ι × ι) ⁻¹' (B ×ˢ Set.univ) = ∅ := by
      ext j; simp [h]
    simp [mg_sup, this, h]

/-- 纤维差的基数不超过全差的基数：`j ↦ (i, j)` 单射。 -/
theorem mg_card_fiber_diff_le (i : ι) (X Y : Set (ι × ι)) :
    #↥((Prod.mk i ⁻¹' X) \ (Prod.mk i ⁻¹' Y)) ≤ #↥(X \ Y) :=
  Cardinal.mk_le_of_injective (f := fun j : ↥((Prod.mk i ⁻¹' X) \ (Prod.mk i ⁻¹' Y)) =>
    (⟨(i, j.1), j.2.1, j.2.2⟩ : ↥(X \ Y))) fun _a _b h =>
    Subtype.ext (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).2

/-- `s` 单调：`V` uniform 且 `X ⊆* Y` 时 `s(X) ⊆ s(Y)`。
原文论证：`i ∈ s(X)` 时 `|X_i \ Y_i| < κ`，`V` uniform 迫使 `Y_i ∈ V`。 -/
theorem mg_sup_mono (hV : mg_uniform V #ι) {X Y : Set (ι × ι)}
    (h : mg_sub_star X Y) : mg_sup V X ⊆ mg_sup V Y := by
  intro i hi
  by_contra hY
  have hcompl : (Prod.mk i ⁻¹' Y)ᶜ ∈ V :=
    Ultrafilter.compl_mem_iff_notMem.mpr hY
  have hdiff : (Prod.mk i ⁻¹' X) \ (Prod.mk i ⁻¹' Y) ∈ V := by
    rw [Set.sdiff_eq]
    exact inter_mem hi hcompl
  exact hV _ hdiff (lt_of_le_of_lt (mg_card_fiber_diff_le i X Y) h)

/-- `s` 把 `H` 满射到 `U`：`B ∈ U` 由圆柱 `B ×ˢ univ ∈ H` 实现。
连同 `mg_sup_mono` 即原文的 monotone cofinal。 -/
theorem mg_sup_surjOn (B : Set ι) (hB : B ∈ U) :
    ∃ X ∈ mg_fub U V, mg_sup V X = B :=
  ⟨B ×ˢ Set.univ, mg_mem_fub.mpr (by rw [mg_sup_cyl]; exact hB), mg_sup_cyl B⟩

/-- `V` uniform 则 `H` uniform：小集的每行纤维都小，支撑为空。 -/
theorem mg_fub_uniform (hV : mg_uniform V #ι) : mg_uniform (mg_fub U V) #ι := by
  intro X hX hlt
  have hempty : mg_sup V X = ∅ := by
    ext i
    simp only [mg_sup, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hi
    have hle : #(Prod.mk i ⁻¹' X) ≤ #X :=
      Cardinal.mk_le_of_injective (f := fun j : Prod.mk i ⁻¹' X =>
        (⟨(i, j.1), j.2⟩ : X)) fun a b h =>
        Subtype.ext (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).2
    exact hV _ hi (lt_of_le_of_lt hle hlt)
  rw [mg_mem_fub, hempty] at hX
  exact absurd (Filter.empty_mem_iff_bot.mp hX) (Ultrafilter.neBot U).ne

/-- κ-完备：少于 `#ι` 个成员的交仍是成员。 -/
def mg_kcomplete (U : Ultrafilter ι) : Prop :=
  ∀ s : Set (Set ι), #s < #ι → (∀ A ∈ s, A ∈ U) → ⋂₀ s ∈ U

/-- `U V` 皆 κ-完备则 `H` κ-完备。
原文路线：先在 `U` 中交支撑，再在 `V` 中交纤维。 -/
theorem mg_fub_kcomplete (hU : mg_kcomplete U) (hV : mg_kcomplete V)
    (s : Set (Set (ι × ι))) (hs : #s < #ι)
    (hmem : ∀ X ∈ s, X ∈ mg_fub U V) : ⋂₀ s ∈ mg_fub U V := by
  rw [mg_mem_fub]
  refine mem_of_superset (x := ⋂₀ (mg_sup V '' s)) ?_ ?_
  · apply hU
    · exact lt_of_le_of_lt Cardinal.mk_image_le hs
    · rintro _ ⟨X, hX, rfl⟩
      exact mg_mem_fub.mp (hmem X hX)
  · intro i hi
    rw [Set.mem_sInter] at hi
    have hfiber : Prod.mk i ⁻¹' ⋂₀ s = ⋂₀ ((Prod.mk i ⁻¹' ·) '' s) := by
      ext j
      simp
    rw [mg_sup, Set.mem_ofPred_eq, hfiber]
    apply hV
    · exact lt_of_le_of_lt Cardinal.mk_image_le hs
    · rintro _ ⟨X, hX, rfl⟩
      exact hi (mg_sup V X) ⟨X, hX, rfl⟩

/-- 普通 Galvin 性质 `Gal(U, μ)`：任意族有基数 `μ` 的子族，
其成员有公共下界 `X ∈ U`（等价于交属于 `U`）。 -/
def mg_gal (U : Ultrafilter ι) (μ : Cardinal) : Prop :=
  ∀ (ξ : Type) (B : ξ → Set ι), (∀ a, B a ∈ U) →
    ∃ s : Set ξ, #s = μ ∧ ∃ X ∈ U, ∀ a ∈ s, X ⊆ B a

/-- 几乎 Galvin 性质 `Gal*(H, μ)`：公共下界放宽为几乎包含。 -/
def mg_gal_star (H : Ultrafilter (ι × ι)) (μ : Cardinal) : Prop :=
  ∀ (ξ : Type) (B : ξ → Set (ι × ι)), (∀ a, B a ∈ H) →
    ∃ s : Set ξ, #s = μ ∧ ∃ X ∈ H, ∀ a ∈ s, mg_sub_star X (B a)

/-- 圆柱转移（逆否形）：`Gal*(H, μ) ⟹ Gal(U, μ)`。
`B` 族的圆柱族取几乎伪交 `X`，则 `s(X) ∈ U` 且含于每个对应的 `B`。 -/
theorem mg_gal_of_gal_star (hV : mg_uniform V #ι) {μ : Cardinal}
    (h : mg_gal_star (mg_fub U V) μ) : mg_gal U μ := by
  intro ξ B hB
  obtain ⟨s, hs, X, hX, hsub⟩ := h ξ (fun a => B a ×ˢ Set.univ) fun a =>
    mg_mem_fub.mpr (by rw [mg_sup_cyl]; exact hB a)
  exact ⟨s, hs, mg_sup V X, mg_mem_fub.mp hX, fun a ha =>
    mg_sup_cyl (B a) ▸ mg_sup_mono hV (hsub a ha)⟩

/-- 主结论：`¬Gal(U, μ) ⟹ ¬Gal*(H, μ)`，见证族即原见证的圆柱族。 -/
theorem mg_not_gal_star_of_not_gal (hV : mg_uniform V #ι) {μ : Cardinal}
    (h : ¬ mg_gal U μ) : ¬ mg_gal_star (mg_fub U V) μ :=
  fun hg => h (mg_gal_of_gal_star hV hg)

end Mg
