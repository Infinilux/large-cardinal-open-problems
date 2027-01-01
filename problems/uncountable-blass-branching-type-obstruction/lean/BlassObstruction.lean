import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Order.RelClasses

/-!
# 不可数 Blass 分拆关系的 ZF 障碍（整题形式化）

原文：`problems/uncountable-blass-branching-type-obstruction/PaperProof.md`
（Lücke–Schlicht–Weinert 问题 1.3.10(1)/5.0.2 的否定回答）。

覆盖范围：原文定理全部结论——
1. 存在二染色 `d`（原文 (B)，其余四元组染 0），且 `d` 对有界拓扑连续
   （形式化为：每组四元组的颜色由某个长度 `< κ` 的共同初始段决定）；
2. 每个与 `X = κ → Bool` 字典序同构的子序（形式化为字典序嵌入 `e` 的像）
   都含有两个同为 skew 分支型 `(1,0,2)`（即相邻首差 `q < p < r`）而颜色不同的四元组。

编码说明：原文在 ZF 中由 `κ > ω`、`κ` 为初始序数、`κ^{<κ} = κ` 推出三条事实，
Lean 中打包为假设（原文 §1 及引言逐条给出推导）：
- `hreg`：可数个 `< κ` 的序数有 `< κ` 的上界（§1 正则性 + `κ > ω`）；
- `hinjT`：真前缀集 `T` 可单射进 `κ`（即 `T` 上有良序 `≺`，由 `κ^{<κ} = κ` 给出）；
- `htail`：每个尾段 `[α, κ)` 含 `κ` 的严格单调拷贝（`ξ ↦ α + ξ`，锥 `N_s ≅ X` 的实质）。
其余全部论证（§2 的 (A)、锥内拷贝、§3 染色与连续性、§4 两色四元组）逐字按原文路线。
-/

namespace Blass

attribute [local instance] Classical.propDecidable

open Cardinal

variable {κ : Type} [LinearOrder κ] [IsWellOrder κ (· < ·)] [Nonempty κ]

/-- `X = {}^κ 2`。 -/
abbrev X (κ : Type) := κ → Bool

/-- 真前缀集 `T = {}^{<κ} 2`：长度 `α < κ` 的初始段。 -/
abbrev T (κ : Type) [LinearOrder κ] := Σ α : κ, ({ξ // ξ < α} → Bool)

/-- 字典序：首个不同坐标处 `false < true`。 -/
def lexLt (x y : X κ) : Prop :=
  ∃ ξ, x ξ = false ∧ y ξ = true ∧ ∀ η < ξ, x η = y η

/-- 首差 `δ(x,y)`（`x ≠ y` 时有意义；`x = y` 时取任意值，不使用）。 -/
noncomputable def δ (x y : X κ) : κ :=
  if h : ∃ ξ, x ξ ≠ y ξ then
    WellFounded.min (IsWellOrder.wf : WellFounded ((· < ·) : κ → κ → Prop)) {ξ | x ξ ≠ y ξ} h
  else Classical.choice ‹Nonempty κ›

variable {x y z w : X κ}

theorem δ_spec (h : x ≠ y) : x (δ x y) ≠ y (δ x y) ∧ ∀ η < δ x y, x η = y η := by
  have hex : ∃ ξ, x ξ ≠ y ξ := by
    by_contra hc
    push_neg at hc
    exact h (funext fun ξ => by simpa using hc ξ)
  unfold δ
  rw [dif_pos hex]
  constructor
  · exact WellFounded.min_mem (IsWellOrder.wf : WellFounded ((· < ·) : κ → κ → Prop)) {ξ | x ξ ≠ y ξ} hex
  · intro η hη
    by_contra hne
    exact absurd hη (not_lt.mpr (WellFounded.min_le (IsWellOrder.wf : WellFounded ((· < ·) : κ → κ → Prop)) hne))

theorem δ_ne (h : x ≠ y) : x (δ x y) ≠ y (δ x y) := (δ_spec h).1

theorem δ_agree (h : x ≠ y) {η : κ} (hη : η < δ x y) : x η = y η := (δ_spec h).2 η hη

theorem δ_symm (h : x ≠ y) : δ x y = δ y x := by
  have hex : ∃ ξ, x ξ ≠ y ξ := ⟨δ x y, δ_ne h⟩
  have hex' : ∃ ξ, y ξ ≠ x ξ := ⟨δ x y, fun he => δ_ne h he.symm⟩
  unfold δ
  rw [dif_pos hex, dif_pos hex']
  congr 2
  ext ξ
  simp [ne_comm]

/-- 在 `η` 以下处处相同、在 `η` 处不同，则首差恰为 `η`。 -/
theorem δ_eq_of {η : κ} (hbelow : ∀ η' < η, x η' = y η') (hat : x η ≠ y η) : δ x y = η := by
  have hne : x ≠ y := fun he => hat (by rw [he])
  apply le_antisymm
  · -- δ ≤ η：η 属于不同集
    unfold δ
    rw [dif_pos (show ∃ ξ, x ξ ≠ y ξ from ⟨η, hat⟩)]
    exact WellFounded.min_le (IsWellOrder.wf : WellFounded ((· < ·) : κ → κ → Prop)) hat
  · by_contra hlt
    push_neg at hlt
    exact δ_ne hne (hbelow _ hlt)

/-- 在 `α` 以下处处相同（且 `x ≠ y`），则 `α ≤ δ(x,y)`。 -/
theorem le_δ_of_agree {α : κ} (h : x ≠ y) (hag : ∀ η < α, x η = y η) : α ≤ δ x y := by
  by_contra hlt
  push_neg at hlt
  exact δ_ne h (hag _ hlt)

theorem lexLt_of_agree {η : κ} (hbelow : ∀ η' < η, x η' = y η')
    (hx : x η = false) (hy : y η = true) : lexLt x y :=
  ⟨η, hx, hy, hbelow⟩

theorem lexLt_iff (h : x ≠ y) : lexLt x y ↔ x (δ x y) = false ∧ y (δ x y) = true := by
  constructor
  · rintro ⟨ξ, hx, hy, hbelow⟩
    have hδ : δ x y = ξ := δ_eq_of hbelow (by rw [hx, hy]; simp)
    rw [hδ]; exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨δ x y, hx, hy, fun η hη => δ_agree h hη⟩

theorem lexLt_irrefl (x : X κ) : ¬ lexLt x x := by
  rintro ⟨ξ, hx, hy, -⟩; rw [hx] at hy; exact Bool.false_ne_true hy

theorem lexLt_asymm (h : lexLt x y) : ¬ lexLt y x := by
  have hne : x ≠ y := fun he => lexLt_irrefl x (he ▸ h)
  rw [lexLt_iff hne] at h
  rw [lexLt_iff (Ne.symm hne), ← δ_symm hne]
  rintro ⟨h1, h2⟩; rw [h.1] at h2; exact Bool.false_ne_true h2

theorem lexLt_trans (h₁ : lexLt x y) (h₂ : lexLt y z) : lexLt x z := by
  obtain ⟨ξ, hx, hy, hb₁⟩ := h₁
  obtain ⟨ζ, hy', hz, hb₂⟩ := h₂
  rcases lt_trichotomy ξ ζ with h | h | h
  · refine ⟨ξ, hx, ?_, fun η hη => (hb₁ η hη).trans (hb₂ η (hη.trans h))⟩
    rw [← hb₂ ξ h]; exact hy
  · subst h; rw [hy] at hy'; exact absurd hy' (by simp)
  · refine ⟨ζ, ?_, hz, fun η hη => (hb₁ η (hη.trans h)).trans (hb₂ η hη)⟩
    rw [hb₁ ζ h]; exact hy'

theorem lexLt_trichotomy (h : x ≠ y) : lexLt x y ∨ lexLt y x := by
  rcases Bool.eq_false_or_eq_true (x (δ x y)) with hx | hx
  · right
    rw [lexLt_iff (Ne.symm h), ← δ_symm h]
    refine ⟨?_, hx⟩
    rcases Bool.eq_false_or_eq_true (y (δ x y)) with hy | hy
    · exact absurd (hx.trans hy.symm) (δ_ne h)
    · exact hy
  · left
    rw [lexLt_iff h]
    refine ⟨hx, ?_⟩
    rcases Bool.eq_false_or_eq_true (y (δ x y)) with hy | hy
    · exact hy
    · exact absurd (hx.trans hy.symm) (δ_ne h)

theorem ne_of_lexLt (h : lexLt x y) : x ≠ y := fun he => lexLt_irrefl x (he ▸ h)

/-- 前缀 `x ↾ α ∈ T`。 -/
def pref (x : X κ) (α : κ) : T κ := ⟨α, fun ξ => x ξ⟩

theorem pref_inj {α : κ} (h : pref x α = pref y α) : ∀ η < α, x η = y η := by
  intro η hη
  simpa [pref] using congrFun (eq_of_heq (Sigma.ext_iff.mp h).2) ⟨η, hη⟩

theorem pref_eq_of_agree {α : κ} (h : ∀ η < α, x η = y η) : pref x α = pref y α := by
  exact Sigma.ext rfl (heq_of_eq (funext fun ⟨η, hη⟩ => h η hη))

/-- 子锥 `C(α,s,b) = {x : x ↾ α = s ∧ x α = b}`，即原文 `N_{s⌢b}`。 -/
def cone (α : κ) (s : {ξ // ξ < α} → Bool) (b : Bool) : Set (X κ) :=
  {x | (∀ η (hη : η < α), x η = s ⟨η, hη⟩) ∧ x α = b}

/-- 锥在字典序下凸（原文 §2 开头）。 -/
theorem cone_convex {α : κ} {s : {ξ // ξ < α} → Bool} {b : Bool}
    (hx : x ∈ cone α s b) (hz : z ∈ cone α s b)
    (h₁ : lexLt x y) (h₂ : lexLt y z) : y ∈ cone α s b := by
  obtain ⟨hxb, hxa⟩ := hx
  obtain ⟨hzb, hza⟩ := hz
  by_contra hy
  by_cases hbelow : ∀ η (hη : η < α), y η = s ⟨η, hη⟩
  · have hα : y α ≠ b := fun hb => hy ⟨hbelow, hb⟩
    rcases Bool.eq_false_or_eq_true b with hb | hb <;>
      rcases Bool.eq_false_or_eq_true (y α) with hyα | hyα
    · exact hα (hyα.trans hb.symm)
    · exact lexLt_asymm h₁ (lexLt_of_agree
        (fun η hη => by rw [hbelow η hη, hxb η hη]) hyα (by rw [hxa, hb]))
    · exact lexLt_asymm h₂ (lexLt_of_agree
        (fun η hη => by rw [hzb η hη, hbelow η hη]) (by rw [hza, hb]) hyα)
    · exact hα (hyα.trans hb.symm)
  · push_neg at hbelow
    obtain ⟨η₀, hη₀, hne₀⟩ := hbelow
    set S : Set κ := {η | ∃ hη : η < α, y η ≠ s ⟨η, hη⟩} with hS
    have hSne : S.Nonempty := ⟨η₀, hη₀, hne₀⟩
    set η := WellFounded.min (IsWellOrder.wf : WellFounded ((· < ·) : κ → κ → Prop)) S hSne with hηdef
    obtain ⟨hηα, hηne⟩ := WellFounded.min_mem (IsWellOrder.wf : WellFounded ((· < ·) : κ → κ → Prop)) S hSne
    have hmin : ∀ η' < η, ∀ hη' : η' < α, y η' = s ⟨η', hη'⟩ := by
      intro η' hη' hη'α
      by_contra hc
      exact absurd hη' (not_lt.mpr (WellFounded.min_le (IsWellOrder.wf : WellFounded ((· < ·) : κ → κ → Prop)) (show η' ∈ S from ⟨hη'α, hc⟩)))
    have hagree_x : ∀ η' < η, x η' = y η' := fun η' hη' => by
      rw [hxb η' (hη'.trans hηα), hmin η' hη' (hη'.trans hηα)]
    have hagree_z : ∀ η' < η, z η' = y η' := fun η' hη' => by
      rw [hzb η' (hη'.trans hηα), hmin η' hη' (hη'.trans hηα)]
    rcases Bool.eq_false_or_eq_true (y η) with hyη | hyη <;>
      rcases Bool.eq_false_or_eq_true (s ⟨η, hηα⟩) with hsη | hsη
    · exact hηne (hyη.trans hsη.symm)
    · exact lexLt_asymm h₂ (lexLt_of_agree hagree_z (by rw [hzb η hηα, hsη]) hyη)
    · exact lexLt_asymm h₁ (lexLt_of_agree (fun η' hη' => (hagree_x η' hη').symm)
        hyη (by rw [hxb η hηα, hsη]))
    · exact hηne (hyη.trans hsη.symm)


/-! ## 原文假设的打包形式（见文件头说明） -/

variable (hreg : ∀ f : ℕ → κ, ∃ β, ∀ i, f i < β)
variable (injT : T κ → κ) (hinjT : Function.Injective injT)
variable (htail : ∀ α : κ, ∃ φ : κ → κ, StrictMono φ ∧ ∀ ξ, α ≤ φ ξ)

include hreg in
theorem exists_gt (α : κ) : ∃ β, α < β := by
  obtain ⟨β, hβ⟩ := hreg (fun _ => α)
  exact ⟨β, hβ 0⟩

include hreg in
theorem exists_gt_pair (a b : κ) : ∃ γ, a < γ ∧ b < γ := by
  obtain ⟨β, hβ⟩ := hreg (fun i => if i = 0 then a else b)
  exact ⟨β, by simpa using hβ 0, by simpa using hβ 1⟩

include hreg in
theorem exists_gt_triple (a b c : κ) : ∃ γ, a < γ ∧ b < γ ∧ c < γ := by
  obtain ⟨β, hβ⟩ := hreg (fun i => if i = 0 then a else if i = 1 then b else c)
  exact ⟨β, by simpa using hβ 0, by simpa using hβ 1, by simpa using hβ 2⟩

include hreg in
/-- `κ` 无最大元给出严格单调的 `ι : ℕ → κ`（原文 `κ > ω` 的一面）。 -/
noncomputable def ιSeq : ℕ → κ
  | 0 => Classical.choice ‹Nonempty κ›
  | n + 1 => Classical.choose (exists_gt hreg (ιSeq n))

include hreg in
theorem ιSeq_succ_gt (n : ℕ) : ιSeq hreg n < ιSeq hreg (n + 1) :=
  Classical.choose_spec (exists_gt hreg (ιSeq hreg n))

include hreg in
theorem ιSeq_strictMono : StrictMono (ιSeq hreg) :=
  strictMono_nat_of_lt_succ (ιSeq_succ_gt hreg)

include hreg in
theorem aleph0_le_mk : ℵ₀ ≤ #κ := by
  rw [← Cardinal.mk_nat]
  exact Cardinal.mk_le_of_injective (ιSeq_strictMono hreg).injective

/-- Cantor：无单射 `X → κ`（原文 §2 末）。 -/
theorem no_inj_X : ¬ ∃ f : X κ → κ, Function.Injective f := by
  rintro ⟨f, hf⟩
  -- 由单射得满射 κ → X，再对角化
  set g : κ → X κ := fun ξ =>
    if h : ∃ x, f x = ξ then Classical.choose h else fun _ => false with hg
  have hsurj : Function.Surjective g := by
    intro x
    refine ⟨f x, ?_⟩
    simp only [hg]
    rw [dif_pos ⟨x, rfl⟩]
    exact hf (Classical.choose_spec (show ∃ x', f x' = f x from ⟨x, rfl⟩))
  obtain ⟨ξ, hξ⟩ := hsurj (fun η => !(g η η))
  have := congrFun hξ ξ
  simp at this

include hreg hinjT in
/-- `(T × Bool × Bool) ⊕ Unit ↪ κ`：无限良序基数的标准算术（原文 §2）。 -/
theorem code_inj : ∃ f : (T κ × Bool × Bool) ⊕ Unit → κ, Function.Injective f := by
  have hκ : ℵ₀ ≤ #κ := aleph0_le_mk hreg
  have hT : #(T κ) ≤ #κ := Cardinal.mk_le_of_injective hinjT
  have h2 : (2 : Cardinal) ≤ #κ := Cardinal.ofNat_le_aleph0.trans hκ
  have h1 : (1 : Cardinal) ≤ #κ := Cardinal.one_le_aleph0.trans hκ
  have hmul : #κ * 2 = #κ := Cardinal.mul_eq_left hκ h2 two_ne_zero
  have hle : #((T κ × Bool × Bool) ⊕ Unit) ≤ #κ := by
    rw [Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.mk_prod, Cardinal.mk_bool,
      Cardinal.mk_unit]
    simp only [Cardinal.lift_id]
    calc #(T κ) * (2 * 2) + 1 ≤ #κ * (2 * 2) + 1 :=
          add_le_add (mul_le_mul' hT le_rfl) le_rfl
      _ = #κ + 1 := by rw [← mul_assoc, hmul, hmul]
      _ = #κ := Cardinal.add_eq_left hκ h1
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle
  exact ⟨f, f.injective⟩

/-! ## §3 染色 (B) 与连续性 -/

/-- 原文染色 `d`：`q < p < r` 时比较 `x ↾ r ≺ y ↾ r`（`≺` 由 `injT` 给出），
`false = 0`，`true = 1`；其余四元组染 `0`。 -/
noncomputable def color (x y z w : X κ) : Bool :=
  if δ y z < δ x y ∧ δ x y < δ z w then
    decide (injT (pref y (δ z w)) < injT (pref x (δ z w)))
  else false

include hreg injT in
/-- 颜色由某个长度 `< κ` 的共同初始段决定（有界拓扑连续性，原文 §3 末；
定义域为相邻互异的四元组，与原文 `[X]^4` 一致）。 -/
theorem color_continuous {x y z w : X κ} (hxy : x ≠ y) (hyz : y ≠ z) (hzw : z ≠ w) :
    ∃ L : κ, ∀ x' y' z' w' : X κ,
      (∀ η < L, x' η = x η) → (∀ η < L, y' η = y η) →
      (∀ η < L, z' η = z η) → (∀ η < L, w' η = w η) →
      color injT x' y' z' w' = color injT x y z w := by
  obtain ⟨L, hL1, hL2, hL3⟩ := exists_gt_triple hreg (δ x y) (δ y z) (δ z w)
  refine ⟨L, fun x' y' z' w' hx hy hz hw => ?_⟩
  have hδ : ∀ {a b a' b' : X κ}, a ≠ b → δ a b < L →
      (∀ η < L, a' η = a η) → (∀ η < L, b' η = b η) → δ a' b' = δ a b := by
    intro a b a' b' hab hlt ha hb
    apply δ_eq_of
    · intro η hη
      rw [ha η (hη.trans hlt), δ_agree hab hη, hb η (hη.trans hlt)]
    · rw [ha _ hlt, hb _ hlt]
      exact δ_ne hab
  have e1 := hδ hxy hL1 hx hy
  have e2 := hδ hyz hL2 hy hz
  have e3 := hδ hzw hL3 hz hw
  unfold color
  rw [e1, e2, e3,
    pref_eq_of_agree (fun η hη => hx η (hη.trans hL3)),
    pref_eq_of_agree (fun η hη => hy η (hη.trans hL3))]


/-! ## §2 锥内拷贝与 (A) -/

/-- 把 `X` 平移嵌入锥 `N_{v↾γ}`：`φ` 坐标处放 `x`，其余坐标放 `v`
（原文 `N_{v↾γ} ≅ X` 的嵌入方向）。 -/
noncomputable def shiftEmb (v : X κ) (φ : κ → κ) (x : X κ) : X κ :=
  fun η => if h : ∃ ξ, φ ξ = η then x (Classical.choose h) else v η

theorem shiftEmb_at {v : X κ} {φ : κ → κ} (hφ : Function.Injective φ)
    (x : X κ) (ξ : κ) : shiftEmb v φ x (φ ξ) = x ξ := by
  unfold shiftEmb
  rw [dif_pos ⟨ξ, rfl⟩]
  congr 1
  exact hφ (Classical.choose_spec (show ∃ ξ', φ ξ' = φ ξ from ⟨ξ, rfl⟩))

theorem shiftEmb_below {v : X κ} {φ : κ → κ} {γ : κ}
    (hφγ : ∀ ξ, γ ≤ φ ξ) (x : X κ) {η : κ} (hη : η < γ) :
    shiftEmb v φ x η = v η := by
  unfold shiftEmb
  rw [dif_neg]
  rintro ⟨ξ, hξ⟩
  exact absurd (hξ ▸ hφγ ξ) (not_le.mpr hη)

theorem shiftEmb_lexMono {v : X κ} {φ : κ → κ} (hφ : StrictMono φ)
    {a b : X κ} (h : lexLt a b) : lexLt (shiftEmb v φ a) (shiftEmb v φ b) := by
  have hab : a ≠ b := ne_of_lexLt h
  rw [lexLt_iff hab] at h
  refine ⟨φ (δ a b), ?_, ?_, ?_⟩
  · rw [shiftEmb_at hφ.injective]; exact h.1
  · rw [shiftEmb_at hφ.injective]; exact h.2
  · intro η hη
    by_cases hηφ : ∃ ξ, φ ξ = η
    · obtain ⟨ξ, rfl⟩ := hηφ
      rw [shiftEmb_at hφ.injective, shiftEmb_at hφ.injective]
      exact δ_agree hab (by
        by_contra hc
        push_neg at hc
        exact absurd (hφ.monotone hc) (not_le.mpr hη))
    · unfold shiftEmb
      rw [dif_neg hηφ, dif_neg hηφ]

include hreg htail in
/-- 字典序嵌入 `e` 的像与锥的交中若有三元，则锥内含 `X` 的拷贝（原文 §2 后半）。 -/
theorem copy_in_cone {e : X κ → X κ}
    (he_mono : ∀ a b, lexLt a b → lexLt (e a) (e b))
    {α : κ} {s : {ξ // ξ < α} → Bool} {b : Bool}
    {a₀ b₀ c₀ : X κ} (hab : lexLt a₀ b₀) (hbc : lexLt b₀ c₀)
    (ha : e a₀ ∈ cone α s b) (hc : e c₀ ∈ cone α s b) :
    ∃ φ : X κ → X κ, (∀ a b, lexLt a b → lexLt (φ a) (φ b)) ∧
      ∀ x, φ x ∈ cone α s b ∧ ∃ u, e u = φ x := by
  obtain ⟨γ, hγ1, hγ2⟩ := exists_gt_pair hreg (δ a₀ b₀) (δ b₀ c₀)
  obtain ⟨φ₀, hφ₀, hφ₀γ⟩ := htail γ
  refine ⟨fun x => e (shiftEmb b₀ φ₀ x),
    fun a b h => he_mono _ _ (shiftEmb_lexMono hφ₀ h), fun x => ⟨?_, _, rfl⟩⟩
  -- shiftEmb b₀ φ₀ x 严格介于 a₀ 与 c₀ 之间，再用锥凸性
  have hleft : lexLt a₀ (shiftEmb b₀ φ₀ x) := by
    have hab' : a₀ ≠ b₀ := ne_of_lexLt hab
    rw [lexLt_iff hab'] at hab
    refine lexLt_of_agree (fun η hη => ?_) hab.1 ?_
    · rw [shiftEmb_below hφ₀γ x (hη.trans hγ1)]
      exact δ_agree hab' hη
    · rw [shiftEmb_below hφ₀γ x hγ1]
      exact hab.2
  have hright : lexLt (shiftEmb b₀ φ₀ x) c₀ := by
    have hbc' : b₀ ≠ c₀ := ne_of_lexLt hbc
    rw [lexLt_iff hbc'] at hbc
    refine lexLt_of_agree (fun η hη => ?_) ?_ hbc.2
    · rw [shiftEmb_below hφ₀γ x (hη.trans hγ2)]
      exact δ_agree hbc' hη
    · rw [shiftEmb_below hφ₀γ x hγ2]
      exact hbc.1
  exact cone_convex ha hc (he_mono _ _ hleft) (he_mono _ _ hright)

/-- 像与锥交中至少三元。 -/
def threeIn (e : X κ → X κ) (α : κ) (s : {ξ // ξ < α} → Bool) (b : Bool) : Prop :=
  ∃ a b' c, a ≠ b' ∧ a ≠ c ∧ b' ≠ c ∧
    (∃ u, e u = a) ∧ (∃ u, e u = b') ∧ (∃ u, e u = c) ∧
    a ∈ cone α s b ∧ b' ∈ cone α s b ∧ c ∈ cone α s b


/-- 原文 §2 编码：像中元素 `u` 若有最小的小锥坐标 `α`，编码为
`(u ↾ α, u α, u 是否为该小锥中像的字典序最小元)`；例外分支编码为 `Unit`。 -/
noncomputable def codeOf (e : X κ → X κ) (u : X κ) : (T κ × Bool × Bool) ⊕ Unit :=
  if h : ∃ α, ¬ threeIn e α (fun ξ => u ξ) (u α) then
    let α := WellFounded.min (IsWellOrder.wf : WellFounded ((· < ·) : κ → κ → Prop))
      {α | ¬ threeIn e α (fun ξ => u ξ) (u α)} h
    Sum.inl (pref u α, u α,
      decide (∀ v, (∃ a, e a = v) → v ∈ cone α (fun ξ => u ξ) (u α) → ¬ lexLt v u))
  else Sum.inr ()

include hreg hinjT in
/-- 原文 (A)：某个 `s` 的两个子锥在像中各含至少三元。 -/
theorem exists_sibling_three {e : X κ → X κ}
    (he_mono : ∀ a b, lexLt a b → lexLt (e a) (e b))
    (he_refl : ∀ a b, lexLt (e a) (e b) → lexLt a b) :
    ∃ α : κ, ∃ s : {ξ // ξ < α} → Bool,
      threeIn e α s false ∧ threeIn e α s true := by
  by_contra hcon
  push_neg at hcon
  -- e 单射
  have he_inj : Function.Injective e := by
    intro a b hab
    by_contra hne
    rcases lexLt_trichotomy hne with h | h
    · exact lexLt_irrefl _ (hab ▸ he_mono a b h)
    · exact lexLt_irrefl _ (hab ▸ he_mono b a h)
  -- 小锥：像交至多二元
  set small : ∀ (α : κ), ({ξ // ξ < α} → Bool) → Bool → Prop :=
    fun α s b => ¬ threeIn e α s b with hsmall
  -- 例外分支至多一条
  have hexc : ∀ u v : X κ, (∃ a, e a = u) → (∃ a, e a = v) → u ≠ v →
      (∃ α, small α (fun ξ => u ξ) (u α)) ∨ (∃ α, small α (fun ξ => v ξ) (v α)) := by
    intro u v hu hv huv
    by_contra hboth
    push_neg at hboth
    obtain ⟨hu', hv'⟩ := hboth
    -- 在首差 d 处分叉，两个子锥各至少三元，与 hcon 矛盾
    set d := δ u v with hd
    have hdu : ¬ small d (fun ξ => u ξ) (u d) := hu' d
    have hdv : ¬ small d (fun ξ => v ξ) (v d) := hv' d
    have hs_eq : (fun ξ : {ξ // ξ < d} => u ξ) = (fun ξ : {ξ // ξ < d} => v ξ) :=
      funext fun ⟨ξ, hξ⟩ => δ_agree huv hξ
    rw [hs_eq] at hdu
    have hne : u d ≠ v d := δ_ne huv
    have ht_u : threeIn e d (fun ξ => v ξ) (u d) :=
      of_not_not (by simpa [hsmall] using hdu)
    have ht_v : threeIn e d (fun ξ => v ξ) (v d) :=
      of_not_not (by simpa [hsmall] using hdv)
    rcases Bool.eq_false_or_eq_true (u d) with hud | hud <;>
      rcases Bool.eq_false_or_eq_true (v d) with hvd | hvd
    · exact hne (hud.trans hvd.symm)
    · rw [hud] at ht_u; rw [hvd] at ht_v; exact hcon d _ ht_v ht_u
    · rw [hud] at ht_u; rw [hvd] at ht_v; exact hcon d _ ht_u ht_v
    · exact hne (hud.trans hvd.symm)
  -- 编码在像上单射
  have hcode_inj : ∀ u v : X κ, (∃ a, e a = u) → (∃ a, e a = v) →
      codeOf e u = codeOf e v → u = v := by
    intro u v hu hv hcode
    by_contra huv
    by_cases hu' : ∃ α, ¬ threeIn e α (fun ξ => u ξ) (u α) <;>
      by_cases hv' : ∃ α, ¬ threeIn e α (fun ξ => v ξ) (v α)
    · -- 两边都有最小小锥坐标
      set α := WellFounded.min (IsWellOrder.wf : WellFounded ((· < ·) : κ → κ → Prop))
        {α | ¬ threeIn e α (fun ξ => u ξ) (u α)} hu' with hαdef
      set β := WellFounded.min (IsWellOrder.wf : WellFounded ((· < ·) : κ → κ → Prop))
        {α | ¬ threeIn e α (fun ξ => v ξ) (v α)} hv' with hβdef
      have hsmall : ¬ threeIn e α (fun ξ => u ξ) (u α) :=
        WellFounded.min_mem _ {α | ¬ threeIn e α (fun ξ => u ξ) (u α)} hu'
      unfold codeOf at hcode
      rw [dif_pos hu', dif_pos hv'] at hcode
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hcode
      obtain ⟨hpref, hαval, hdec⟩ := hcode
      change pref u α = pref v β at hpref
      change u α = v β at hαval
      change decide (∀ t, (∃ a, e a = t) → t ∈ cone α (fun ξ => u ξ) (u α) →
          ¬ lexLt t u) =
        decide (∀ t, (∃ a, e a = t) → t ∈ cone β (fun ξ => v ξ) (v β) →
          ¬ lexLt t v) at hdec
      have hαβ : α = β := congrArg Sigma.fst hpref
      rw [← hαβ] at hpref hαval hdec
      have hagree : ∀ η < α, u η = v η := pref_inj hpref
      have hu_cone : u ∈ cone α (fun ξ => u ξ) (u α) := ⟨fun η _ => rfl, rfl⟩
      have hv_cone : v ∈ cone α (fun ξ => u ξ) (u α) :=
        ⟨fun η hη => (hagree η hη).symm, hαval.symm⟩
      have hu_cone' : u ∈ cone α (fun ξ => v ξ) (v α) :=
        ⟨fun η hη => hagree η hη, hαval⟩
      by_cases hlu : ∀ t, (∃ a, e a = t) → t ∈ cone α (fun ξ => u ξ) (u α) →
          ¬ lexLt t u <;>
        by_cases hlv : ∀ t, (∃ a, e a = t) → t ∈ cone α (fun ξ => v ξ) (v α) →
          ¬ lexLt t v
      · rcases lexLt_trichotomy huv with h | h
        · exact hlv u hu hu_cone' h
        · exact hlu v hv hv_cone h
      · rw [decide_eq_true hlu, decide_eq_false hlv] at hdec
        exact absurd hdec (by decide)
      · rw [decide_eq_false hlu, decide_eq_true hlv] at hdec
        exact absurd hdec (by decide)
      · -- 两边都非最小：凑出小锥中三元，矛盾
        push_neg at hlu hlv
        obtain ⟨p, hp_range, hp_cone, hp_lt⟩ := hlu
        obtain ⟨q, hq_range, hq_cone, hq_lt⟩ := hlv
        -- q 的锥即 u 的锥（前缀与 α 处值相同）
        have hq_cone' : q ∈ cone α (fun ξ => u ξ) (u α) := by
          obtain ⟨hq1, hq2⟩ := hq_cone
          exact ⟨fun η hη => by rw [hq1 η hη]; exact (hagree η hη).symm, by rw [hq2, hαval]⟩
        by_cases hpv : p = v
        · subst hpv
          have hqu : q ≠ u := fun h => by
            subst h; exact lexLt_asymm hp_lt hq_lt
          exact hsmall ⟨q, u, p, hqu, ne_of_lexLt hq_lt, huv,
            hq_range, hu, hv, hq_cone', hu_cone, hv_cone⟩
        · exact hsmall ⟨p, u, v, ne_of_lexLt hp_lt, hpv, huv,
            hp_range, hu, hv, hp_cone, hu_cone, hv_cone⟩
    · unfold codeOf at hcode
      rw [dif_pos hu', dif_neg hv'] at hcode
      exact Sum.inl_ne_inr hcode
    · unfold codeOf at hcode
      rw [dif_neg hu', dif_pos hv'] at hcode
      exact Sum.inr_ne_inl hcode
    · -- 两边都例外，与例外至多一条矛盾
      push_neg at hu' hv'
      rcases hexc u v hu hv huv with ⟨α, hα⟩ | ⟨α, hα⟩
      · exact (by simpa [hsmall] using hα : ¬ threeIn e α (fun ξ => u ξ) (u α)) (hu' α)
      · exact (by simpa [hsmall] using hα : ¬ threeIn e α (fun ξ => v ξ) (v α)) (hv' α)
  -- 复合得单射 X → κ，与 Cantor 矛盾
  obtain ⟨f, hf⟩ := code_inj hreg injT hinjT
  exact no_inj_X ⟨fun x => f (codeOf e (e x)), fun a b hab =>
    he_inj (hcode_inj _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ (hf hab))⟩


/-! ## §4 每个全序拷贝都出现两色 -/

/-- 三个互异元可字典序排序。 -/
theorem lex_sort3 {p q r : X κ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ a b c, lexLt a b ∧ lexLt b c ∧
      (a = p ∨ a = q ∨ a = r) ∧ (b = p ∨ b = q ∨ b = r) ∧ (c = p ∨ c = q ∨ c = r) := by
  rcases lexLt_trichotomy hpq with h1 | h1 <;>
    rcases lexLt_trichotomy hpr with h2 | h2 <;>
    rcases lexLt_trichotomy hqr with h3 | h3
  · exact ⟨p, q, r, h1, h3, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  · exact ⟨p, r, q, h2, h3, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
  · exact absurd (lexLt_trans h1 h3) (lexLt_asymm h2)
  · exact ⟨r, p, q, h2, h1, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨q, p, r, h1, h2, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl)⟩
  · exact absurd (lexLt_trans h3 h1) (lexLt_asymm h2)
  · exact ⟨q, r, p, h3, h2, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl⟩
  · exact ⟨r, q, p, h3, h1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl⟩

include injT hinjT in
/-- Sierpiński 步：相邻首差都 `< r` 的序列，必有相邻两项的 `r`-前缀在 `≺` 下递增
（否则得良序中的无穷下降链，原文 §4）。 -/
theorem sierpinski {c : ℕ → X κ} {r : κ}
    (hne : ∀ i, c i ≠ c (i + 1)) (hδ : ∀ i, δ (c i) (c (i + 1)) < r) :
    ∃ i, injT (pref (c i) r) < injT (pref (c (i + 1)) r) := by
  by_contra hcon
  push_neg at hcon
  -- 于是 injT ∘ pref ∘ c 严格下降，与良序矛盾
  have hdec : ∀ i, injT (pref (c (i + 1)) r) < injT (pref (c i) r) := by
    intro i
    have hpref_ne : pref (c i) r ≠ pref (c (i + 1)) r := by
      intro hp
      exact δ_ne (hne i) (pref_inj hp _ (hδ i))
    exact lt_of_le_of_ne (hcon i)
      (fun h => hpref_ne (hinjT h.symm))
  set f : ℕ → κ := fun i => injT (pref (c i) r) with hf
  obtain ⟨k, hk⟩ := WellFounded.has_min
    (IsWellOrder.wf : WellFounded ((· < ·) : κ → κ → Prop))
    (Set.range f) ⟨f 0, 0, rfl⟩
  obtain ⟨⟨k, rfl⟩, hkmin⟩ := hk
  exact hkmin (f (k + 1)) ⟨k + 1, rfl⟩ (hdec k)

include hreg injT hinjT htail in
/-- **主定理**（原文定理 + §4）：每个与 `X` 字典序同构的子序（`e` 的像）都含
两个同为分支型 `(1,0,2)`（相邻首差 `q < p < r`）而颜色不同的四元组；
故分拆关系 `→_t` 对 `m = 4, n = 2` 不成立。 -/
theorem main {e : X κ → X κ}
    (he_mono : ∀ a b, lexLt a b → lexLt (e a) (e b))
    (he_refl : ∀ a b, lexLt (e a) (e b) → lexLt a b) :
    ∃ a₁ a₂ b₁ b₂ z w : X κ,
      lexLt a₁ a₂ ∧ lexLt a₂ z ∧ lexLt z w ∧
      (∃ u, e u = a₁) ∧ (∃ u, e u = a₂) ∧ (∃ u, e u = z) ∧ (∃ u, e u = w) ∧
      δ a₂ z < δ a₁ a₂ ∧ δ a₁ a₂ < δ z w ∧ color injT a₁ a₂ z w = false ∧
      lexLt b₁ b₂ ∧ lexLt b₂ z ∧
      (∃ u, e u = b₁) ∧ (∃ u, e u = b₂) ∧
      δ b₂ z < δ b₁ b₂ ∧ δ b₁ b₂ < δ z w ∧ color injT b₁ b₂ z w = true := by
  obtain ⟨α, s, hL, hR⟩ := exists_sibling_three hreg injT hinjT he_mono he_refl
  -- 左右子锥各含 X 的拷贝 φL、φR（原文 §2 后半）
  have copy_of_three : ∀ b : Bool, threeIn e α s b →
      ∃ φ : X κ → X κ, (∀ a b, lexLt a b → lexLt (φ a) (φ b)) ∧
        ∀ x, φ x ∈ cone α s b ∧ ∃ u, e u = φ x := by
    intro b hb
    obtain ⟨p, q, r, hpq, hpr, hqr, hp_range, hq_range, hr_range,
      hp_cone, hq_cone, hr_cone⟩ := hb
    obtain ⟨a, b', c, hab, hbc, ha_mem, hb_mem, hc_mem⟩ := lex_sort3 hpq hpr hqr
    have mem_cone : ∀ t : X κ, (t = p ∨ t = q ∨ t = r) → t ∈ cone α s b := by
      rintro t (rfl | rfl | rfl) <;> assumption
    have mem_range : ∀ t : X κ, (t = p ∨ t = q ∨ t = r) → ∃ u, e u = t := by
      rintro t (rfl | rfl | rfl) <;> assumption
    obtain ⟨a₀, rfl⟩ := mem_range a ha_mem
    obtain ⟨b₀, rfl⟩ := mem_range b' hb_mem
    obtain ⟨c₀, rfl⟩ := mem_range c hc_mem
    exact copy_in_cone hreg htail he_mono (he_refl _ _ hab) (he_refl _ _ hbc)
      (mem_cone _ ha_mem) (mem_cone _ hc_mem)
  obtain ⟨φL, hφL_mono, hφL⟩ := copy_of_three false hL
  obtain ⟨φR, hφR_mono, hφR⟩ := copy_of_three true hR
  -- L 中递增、递减序列（原文 §4：初始段特征函数及其补的像）
  set B : ℕ → X κ := fun i ξ => decide (ξ < ιSeq hreg i) with hB
  set A : ℕ → X κ := fun i ξ => decide (ιSeq hreg i ≤ ξ) with hA
  have hι : ∀ i, ιSeq hreg i < ιSeq hreg (i + 1) := ιSeq_succ_gt hreg
  have hB_step : ∀ i, lexLt (B i) (B (i + 1)) := by
    intro i
    refine ⟨ιSeq hreg i, by simp [hB], by simp [hB, hι i], fun η hη => ?_⟩
    simp [hB, hη, hη.trans (hι i)]
  have hA_step : ∀ i, lexLt (A (i + 1)) (A i) := by
    intro i
    refine ⟨ιSeq hreg i, by simp [hA, not_le.mpr (hι i)], by simp [hA],
      fun η hη => ?_⟩
    simp [hA, not_le.mpr hη, not_le.mpr (hη.trans (hι i))]
  set a : ℕ → X κ := fun i => φL (B i) with ha_def
  set bseq : ℕ → X κ := fun i => φL (A i) with hb_def
  have ha_step : ∀ i, lexLt (a i) (a (i + 1)) := fun i => hφL_mono _ _ (hB_step i)
  have hb_step : ∀ i, lexLt (bseq (i + 1)) (bseq i) :=
    fun i => hφL_mono _ _ (hA_step i)
  -- β 界住 α 与全部相邻首差（原文 §1 + §4）
  obtain ⟨β₁, hβ₁⟩ := hreg (fun i => δ (a i) (a (i + 1)))
  obtain ⟨β₂, hβ₂⟩ := hreg (fun i => δ (bseq (i + 1)) (bseq i))
  obtain ⟨β, hβα, hββ₁, hββ₂⟩ := exists_gt_triple hreg α β₁ β₂
  -- R 中两元在 β 以下相同（原文 §4：否则 X ↪ T ↪ κ）
  have hR_pair : ∃ z w : X κ, lexLt z w ∧ z ∈ cone α s true ∧
      w ∈ cone α s true ∧ (∃ u, e u = z) ∧ (∃ u, e u = w) ∧
      ∀ η < β, z η = w η := by
    by_cases hinj : Function.Injective (fun x => pref (φR x) β)
    · exact absurd ⟨fun x => injT (pref (φR x) β),
        hinjT.comp hinj⟩ no_inj_X
    · obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hinj
      have hφne : φR x ≠ φR y := by
        rcases lexLt_trichotomy hne with h | h
        · exact ne_of_lexLt (hφR_mono _ _ h)
        · exact (ne_of_lexLt (hφR_mono _ _ h)).symm
      rcases lexLt_trichotomy hφne with h | h
      · exact ⟨φR x, φR y, h, (hφR x).1, (hφR y).1, (hφR x).2, (hφR y).2,
          pref_inj hxy⟩
      · exact ⟨φR y, φR x, h, (hφR y).1, (hφR x).1, (hφR y).2, (hφR x).2,
          fun η hη => (pref_inj hxy η hη).symm⟩
  obtain ⟨z, w, hzw, hz_cone, hw_cone, hz_range, hw_range, hzw_agree⟩ := hR_pair
  set r := δ z w with hr_def
  have hβr : β ≤ r := le_δ_of_agree (ne_of_lexLt hzw) hzw_agree
  -- L 元与 R 元的首差恰为 α，L 元之间首差 > α
  have cross : ∀ u ∈ cone α s false, ∀ v ∈ cone α s true,
      lexLt u v ∧ δ u v = α := by
    intro u hu v hv
    have hagree : ∀ η < α, u η = v η := fun η hη => by
      rw [hu.1 η hη, hv.1 η hη]
    exact ⟨lexLt_of_agree hagree hu.2 hv.2,
      δ_eq_of hagree (by rw [hu.2, hv.2]; simp)⟩
  have δ_gt_α : ∀ u v : X κ, u ∈ cone α s false → v ∈ cone α s false →
      u ≠ v → α < δ u v := by
    intro u v hu hv huv
    have hagree : ∀ η < α, u η = v η := fun η hη => by
      rw [hu.1 η hη, hv.1 η hη]
    refine lt_of_le_of_ne (le_δ_of_agree huv hagree) (fun h => ?_)
    exact δ_ne huv (by rw [← h, hu.2, hv.2])
  -- Sierpiński 步取 i、j
  obtain ⟨i, hi⟩ := sierpinski injT hinjT
    (fun i => ne_of_lexLt (ha_step i))
    (fun i => ((hβ₁ i).trans hββ₁).trans_le hβr)
  obtain ⟨j, hj⟩ := sierpinski injT hinjT (c := bseq)
    (fun i => (ne_of_lexLt (hb_step i)).symm)
    (fun i => by
      rw [δ_symm (ne_of_lexLt (hb_step i)).symm]
      exact ((hβ₂ i).trans hββ₂).trans_le hβr)
  have hai_cone := (hφL (B i)).1
  have hai1_cone := (hφL (B (i + 1))).1
  have hbj_cone := (hφL (A j)).1
  have hbj1_cone := (hφL (A (j + 1))).1
  refine ⟨a i, a (i + 1), bseq (j + 1), bseq j, z, w,
    ha_step i, (cross _ hai1_cone _ hz_cone).1, hzw,
    (hφL (B i)).2, (hφL (B (i + 1))).2, hz_range, hw_range,
    ?_, ?_, ?_, hb_step j, (cross _ hbj_cone _ hz_cone).1,
    (hφL (A (j + 1))).2, (hφL (A j)).2, ?_, ?_, ?_⟩
  · rw [(cross _ hai1_cone _ hz_cone).2]
    exact δ_gt_α _ _ hai_cone hai1_cone (ne_of_lexLt (ha_step i))
  · exact ((hβ₁ i).trans hββ₁).trans_le hβr
  · unfold color
    have hcond : δ (a (i + 1)) z < δ (a i) (a (i + 1)) ∧
        δ (a i) (a (i + 1)) < δ z w := by
      refine ⟨?_, ((hβ₁ i).trans hββ₁).trans_le hβr⟩
      rw [(cross _ hai1_cone _ hz_cone).2]
      exact δ_gt_α _ _ hai_cone hai1_cone (ne_of_lexLt (ha_step i))
    rw [if_pos hcond, ← hr_def]
    exact decide_eq_false (not_lt.mpr hi.le)
  · rw [(cross _ hbj_cone _ hz_cone).2]
    exact δ_gt_α _ _ hbj1_cone hbj_cone (ne_of_lexLt (hb_step j))
  · rw [← hr_def]
    exact ((hβ₂ j).trans hββ₂).trans_le hβr
  · unfold color
    have hcond : δ (bseq j) z < δ (bseq (j + 1)) (bseq j) ∧
        δ (bseq (j + 1)) (bseq j) < δ z w := by
      refine ⟨?_, ?_⟩
      · rw [(cross _ hbj_cone _ hz_cone).2]
        exact δ_gt_α _ _ hbj1_cone hbj_cone (ne_of_lexLt (hb_step j))
      · rw [← hr_def]
        exact ((hβ₂ j).trans hββ₂).trans_le hβr
    rw [if_pos hcond, ← hr_def]
    exact decide_eq_true hj

end Blass
