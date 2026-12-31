/-
  Dowker 复形的 landmark 更换 contiguity 核心引理（原文 §3）。

  原文路线：A = L ∪ L'，π_L : A → L 为最近网映射（固定 L、d(l, π_L l) ≤ ε）。
  σ 为 Dow_α(W, A) 的单形、由 w 见证时，三角不等式给出
  d(w, π_L l) ≤ d(w, l) + d(l, π_L l) ≤ α + ε，
  间隙条件「无 d(w, l) ∈ (α, α+ε]」迫使 d(w, π_L l) ≤ α。
  于是 σ ∪ π_L(σ) 仍由同一 w 见证：π_L 是单纯映射，
  且与包含的复合 contiguous 于恒等映射，限制在 L 上为恒等。

  最弱强度：只需距离函数的三角不等式，不需要对称性、非负性或度量空间结构；
  ε-网性质只以「d(l, π l) ≤ ε」一条进入。未做：同伦等价的拓扑结论、
  §1 的 C4 障碍、§2 的环长界、§4 的权重扰动界。
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.Tactic.Linarith

namespace Dowker

variable {V : Type*} {d : V → V → ℝ}

/-- Dowker 单形：σ ⊆ A 且存在见证 w ∈ W 使每点 l ∈ σ 有 d w l ≤ α。 -/
def dow_simplex (W A : Set V) (α : ℝ) (σ : Set V) : Prop :=
  σ ⊆ A ∧ ∃ w ∈ W, ∀ l ∈ σ, d w l ≤ α

variable {W A L : Set V} {α ε : ℝ} {π : V → V}

/-- 核心估计：间隙条件下，见证 w 对像点 π l 仍满足 d w (π l) ≤ α。
    这是原文 §3 证明的全部分析内容：三角不等式加间隙假设。 -/
theorem dow_dist_image_le
    (h_tri : ∀ x y z : V, d x z ≤ d x y + d y z)
    (h_gap : ∀ w ∈ W, ∀ l ∈ L, ¬ (α < d w l ∧ d w l ≤ α + ε))
    (h_near : ∀ l ∈ A, d l (π l) ≤ ε)
    (h_img : ∀ l ∈ A, π l ∈ L)
    {w l : V} (hw : w ∈ W) (hl : l ∈ A) (h : d w l ≤ α) :
    d w (π l) ≤ α := by
  by_contra hc
  push Not at hc
  exact h_gap w hw (π l) (h_img l hl)
    ⟨hc, le_trans (h_tri w l (π l)) (add_le_add h (h_near l hl))⟩

/-- Contiguity：σ 为 Dow_α(W, A) 单形时，σ ∪ π '' σ 仍为单形，
    且由同一个见证 w 见证。由此 π '' σ 也是单形（π 单纯），
    包含 ∘ π 与恒等映射 contiguous。 -/
theorem dow_union_image_simplex
    (h_tri : ∀ x y z : V, d x z ≤ d x y + d y z)
    (h_gap : ∀ w ∈ W, ∀ l ∈ L, ¬ (α < d w l ∧ d w l ≤ α + ε))
    (h_near : ∀ l ∈ A, d l (π l) ≤ ε)
    (h_img : ∀ l ∈ A, π l ∈ L)
    {σ : Set V} (hσ : dow_simplex (d := d) W A α σ) :
    ∃ w ∈ W, (∀ l ∈ σ, d w l ≤ α) ∧ ∀ l ∈ σ, d w (π l) ≤ α := by
  obtain ⟨hσA, w, hw, hσw⟩ := hσ
  exact ⟨w, hw, hσw, fun l hl ↦
    dow_dist_image_le h_tri h_gap h_near h_img hw (hσA hl) (hσw l hl)⟩

/-- 单纯性与并单形的打包形式：σ ∪ π '' σ 是 Dow_α(W, A) 的单形，
    π '' σ 是 Dow_α(W, L) 的单形。 -/
theorem dow_contiguous
    (h_tri : ∀ x y z : V, d x z ≤ d x y + d y z)
    (h_gap : ∀ w ∈ W, ∀ l ∈ L, ¬ (α < d w l ∧ d w l ≤ α + ε))
    (h_near : ∀ l ∈ A, d l (π l) ≤ ε)
    (h_img : ∀ l ∈ A, π l ∈ L)
    (h_LA : L ⊆ A)
    {σ : Set V} (hσ : dow_simplex (d := d) W A α σ) :
    dow_simplex (d := d) W A α (σ ∪ π '' σ) ∧
    dow_simplex (d := d) W L α (π '' σ) := by
  obtain ⟨w, hw, h1, h2⟩ :=
    dow_union_image_simplex h_tri h_gap h_near h_img hσ
  refine ⟨⟨?_, w, hw, ?_⟩, ⟨?_, w, hw, ?_⟩⟩
  · exact Set.union_subset hσ.1
      (Set.image_subset_iff.mpr fun l hl ↦ h_LA (h_img l (hσ.1 hl)))
  · rintro l (hl | ⟨x, hx, rfl⟩)
    · exact h1 l hl
    · exact h2 x hx
  · exact Set.image_subset_iff.mpr fun l hl ↦ h_img l (hσ.1 hl)
  · rintro _ ⟨x, hx, rfl⟩
    exact h2 x hx

/-- 限制在 L 上为恒等：π 固定 L 的每一点（最近网映射的定义性质），
    故 σ ⊆ L 时 π '' σ = σ。这是原文「restriction to L is the identity」。 -/
theorem dow_image_eq_of_subset
    (h_fix : ∀ l ∈ L, π l = l)
    {σ : Set V} (hσ : σ ⊆ L) :
    π '' σ = σ :=
  Set.ext fun x ↦ ⟨fun ⟨l, hl, h⟩ ↦ h ▸ by rw [h_fix l (hσ hl)]; exact hl,
    fun hx ↦ ⟨x, hx, h_fix x (hσ hx)⟩⟩

end Dowker
