/-
形式化范围：原文 §7 引理（Goldstern）——幂 Dedekind 有限集是对偶 Dedekind
有限的：满射自映射必单射。完全按原文路线：f 满而不单时必有非周期点 w；
L_n = {x | f^n x = w} 非空（满射迭代）且两两不交（交则 w 周期）；
把 L_n 送到 n、其余送到 0 得 X 到 ℕ 的满射，与幂 Dedekind 有限矛盾。
原文在此引用 Kuratowski 等价（P(X) Dedekind 有限 ⟺ 无 X 到 ω 满射），
此处只证所需方向：满射 g : X → ℕ 的纤维两两不交非空，沿纤维平移得
P(X) 上单而不满的自映射。未做：§7 其余部分（部分满射互达则等势、
两点双序集障碍、定理 2）；ZF 内部版本仓库已有 lean-yesmetazfc/，
此处是 Mathlib 类型层版本，Lean 含选择公理，不验证无选择性。
-/
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Set.Basic
import Mathlib.Tactic

/-- Dedekind 有限：单射自映射必满射。 -/
def dd_finite (α : Type*) : Prop :=
  ∀ f : α → α, Function.Injective f → Function.Surjective f

/-- 幂 Dedekind 有限：幂集 Dedekind 有限。 -/
def dd_power_finite (α : Type*) : Prop := dd_finite (Set α)

/-- 周期点：某正次迭代回到自身。 -/
def dd_periodic {α : Type*} (f : α → α) (x : α) : Prop :=
  ∃ k, 0 < k ∧ f^[k] x = x

variable {α : Type*} {f : α → α}

/-- 迭代的倍数次仍固定周期点。 -/
theorem dd_iterate_mul_periodic {x : α} {k : ℕ} (h : f^[k] x = x) (m : ℕ) :
    f^[k * m] x = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]

/-- 原文第一步：每点皆周期则 f 单射。
周期点 x 的任一前驱 y 本身周期、落在 x 的有限圈上，
故 y = f^[k*p-1] x = f^[k-1] x（k 为 x 的周期、p 为 y 的周期），前驱唯一。 -/
theorem dd_inj_of_all_periodic (h : ∀ x, dd_periodic f x) :
    Function.Injective f := by
  intro a b hab
  obtain ⟨k, hk, hkx⟩ := h (f a)
  -- 前驱由 f^[k-1] (f a) 唯一确定
  have key : ∀ y, f y = f a → y = f^[k - 1] (f a) := by
    intro y hy
    obtain ⟨p, hp, hpy⟩ := h y
    -- y = f^[k*p] y = f^[k*p-1] (f a)
    have h1 : y = f^[k * p - 1] (f a) := by
      have e : k * p = (k * p - 1) + 1 := by
        have : 0 < k * p := Nat.mul_pos hk hp
        omega
      calc y = f^[k * p] y := by rw [Nat.mul_comm]; exact (dd_iterate_mul_periodic hpy k).symm
        _ = f^[k * p - 1] (f y) := by
            rw [e, Function.iterate_add_apply]; rfl
        _ = f^[k * p - 1] (f a) := by rw [hy]
    -- f^[k*p-1] (f a) = f^[k-1] (f a)：多出的 k*(p-1) 次迭代固定 f^[k-1] (f a)
    have h2 : f^[k * p - 1] (f a) = f^[k - 1] (f a) := by
      have e : k * p - 1 = k * (p - 1) + (k - 1) := by
        cases p with
        | zero => omega
        | succ p => simp [Nat.mul_succ]; omega
      rw [e, Function.iterate_add_apply]
      apply dd_iterate_mul_periodic _ (p - 1)
      -- f^[k] (f^[k-1] (f a)) = f^[k-1] (f^[k] (f a)) = f^[k-1] (f a)
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hkx]
    rw [h1, h2]
  rw [key a rfl, key b hab.symm]

/-- 满射 g : α → ℕ 排除幂 Dedekind 有限（Kuratowski 等价所需方向）：
纤维 A n = g⁻¹{n} 两两不交非空，沿纤维平移得 P(α) 上单而不满自映射。 -/
theorem dd_not_power_finite_of_surj_nat {g : α → ℕ}
    (hg : Function.Surjective g) : ¬ dd_power_finite α := by
  classical
  intro hfin
  set A : ℕ → Set α := fun n => g ⁻¹' {n} with hA
  have hAne : ∀ n, (A n).Nonempty := by
    intro n; obtain ⟨x, hx⟩ := hg n; exact ⟨x, hx⟩
  have hAinj : Function.Injective A := by
    intro m n hmn
    by_contra hne
    obtain ⟨x, hx⟩ := hAne m
    have : x ∈ A n := hmn ▸ hx
    have h1 : g x = m := hx
    have h2 : g x = n := this
    exact hne (h1.symm.trans h2)
  -- 平移映射：A n ↦ A (n+1)，其余不动
  set s : Set α → Set α := fun t =>
    if h : ∃ n, t = A n then A (Nat.find h + 1) else t with hs
  have hsA : ∀ n, s (A n) = A (n + 1) := by
    intro n
    simp only [hs]
    rw [dif_pos (⟨n, rfl⟩ : ∃ m, A n = A m)]
    have hfind : Nat.find (⟨n, rfl⟩ : ∃ m, A n = A m) = n := by
      refine le_antisymm (Nat.find_min' _ rfl) ?_
      by_contra hlt
      push Not at hlt
      have hspec := Nat.find_spec (⟨n, rfl⟩ : ∃ m, A n = A m)
      have hcontra := hAinj hspec
      omega
    rw [hfind]
  have hsinj : Function.Injective s := by
    intro t u htu
    by_cases ht : ∃ n, t = A n <;> by_cases hu : ∃ n, u = A n
    · obtain ⟨m, rfl⟩ := ht; obtain ⟨n, rfl⟩ := hu
      rw [hsA, hsA] at htu
      have := hAinj htu
      rw [Nat.add_right_cancel_iff] at this
      rw [this]
    · obtain ⟨m, rfl⟩ := ht
      rw [hsA] at htu
      simp only [hs, dif_neg hu] at htu
      exact absurd ⟨m + 1, htu.symm⟩ hu
    · obtain ⟨n, rfl⟩ := hu
      rw [hsA] at htu
      simp only [hs, dif_neg ht] at htu
      exact absurd ⟨n + 1, htu⟩ ht
    · simp only [hs, dif_neg ht, dif_neg hu] at htu
      exact htu
  -- s 满射将迫使 A 0 在像中，但像中纤维指标 ≥1、非纤维不动
  obtain ⟨t, ht⟩ := hfin s hsinj (A 0)
  by_cases ht' : ∃ n, t = A n
  · obtain ⟨n, rfl⟩ := ht'
    rw [hsA] at ht
    exact absurd (hAinj ht) (by simp)
  · simp only [hs, dif_neg ht'] at ht
    exact ht' ⟨0, ht⟩

/-- 主定理（原文 §7 引理）：幂 Dedekind 有限 ⟹ 满射自映射单射。 -/
theorem dd_inj_of_surj_of_power_finite (hfin : dd_power_finite α)
    (hf : Function.Surjective f) : Function.Injective f := by
  classical
  by_contra hninj
  -- f 不单则有非周期点 w（每点周期已证单射）
  obtain ⟨w, hw⟩ : ∃ w, ¬ dd_periodic f w := by
    by_contra hcon
    push Not at hcon
    exact hninj (dd_inj_of_all_periodic hcon)
  -- L_n 非空：f^[n] 满射
  have hL : ∀ n, ∃ x, f^[n] x = w := fun n => hf.iterate n w
  -- g 把 L_n 送到最小的 n、其余送到 0；原文的「其余送 0」由 dif_neg 分支给出
  set g : α → ℕ := fun x =>
    if h : ∃ n, f^[n] x = w then Nat.find h else 0 with hg
  have hgsurj : Function.Surjective g := by
    intro n
    obtain ⟨x, hx⟩ := hL n
    refine ⟨x, ?_⟩
    have hex : ∃ m, f^[m] x = w := ⟨n, hx⟩
    simp only [hg, dif_pos hex]
    -- Nat.find ≤ n；若 < n 则 w 周期，矛盾（L_m ∩ L_n = ∅）
    have hle : Nat.find hex ≤ n := Nat.find_min' _ hx
    have hspec : f^[Nat.find hex] x = w := Nat.find_spec hex
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq
    · exfalso
      apply hw
      refine ⟨n - Nat.find hex, by omega, ?_⟩
      have e : n = (n - Nat.find hex) + Nat.find hex := by omega
      calc f^[n - Nat.find hex] w
          = f^[n - Nat.find hex] (f^[Nat.find hex] x) := by rw [hspec]
        _ = f^[n] x := by rw [← Function.iterate_add_apply, ← e]
        _ = w := hx
  exact dd_not_power_finite_of_surj_nat hgsurj hfin
