import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Common

/-!
# 无限 Ramsey 定理（增序元组版）

原文 §3 用普通无限 Ramsey 定理把无限集 `A` 细化为对有限多个公式齐性的无限子集。
Mathlib 没有无限 Ramsey，这里自证：任意 `r` 元增序元组的二染色，
任意无限集都有无限齐性子集。对 `r` 归纳，对角线构造。
-/

namespace Pai

/-- `Set.Iic a`（自然数）有限。 -/
theorem pai_finite_Iic (a : ℕ) : (Set.Iic a).Finite :=
  Set.Finite.subset (Finset.finite_toSet (Finset.range (a + 1)))
    (fun x hx => by simp at hx ⊢; omega)

/-- 无限集含任意长度的严格增序列（值域在集内）。 -/
theorem pai_exists_strictMono_mem {A : Set ℕ} (hA : A.Infinite) (r : ℕ) :
    ∃ x : Fin r → ℕ, StrictMono x ∧ ∀ i, x i ∈ A := by
  induction r with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨x, hx, hxA⟩ := ih
    -- 取比已有元组末项更大的元素接在后面；`r = 0` 时任取。
    by_cases hr : r = 0
    · subst hr
      obtain ⟨a, ha⟩ := hA.nonempty
      exact ⟨fun _ => a, fun i j h => by have h1 : i.val < j.val := h; have := i.2; have := j.2; omega, fun _ => ha⟩
    · have hlt : ∃ a ∈ A, x ⟨r - 1, by omega⟩ < a := by
        by_contra h
        push Not at h
        exact hA (Set.Finite.subset (pai_finite_Iic _) fun a ha => h a ha)
      obtain ⟨a, haA, ha⟩ := hlt
      refine ⟨fun i => if h : i.val < r then x ⟨i.val, h⟩ else a, ?_, fun i => ?_⟩
      · intro i j hij
        have hij' : i.val < j.val := hij
        dsimp only
        by_cases hi : i.val < r <;> by_cases hj : j.val < r
        · rw [dif_pos hi, dif_pos hj]
          exact hx hij'
        · rw [dif_pos hi, dif_neg hj]
          exact lt_of_le_of_lt (hx.monotone (by
            show (⟨i.val, hi⟩ : Fin r) ≤ ⟨r - 1, by omega⟩
            simp only [Fin.le_def]; omega)) ha
        · omega
        · omega
      · dsimp only
        by_cases hi : i.val < r
        · rw [dif_pos hi]; exact hxA _
        · rw [dif_neg hi]; exact haA

/-- 无限 Ramsey：二染色增序 `r` 元组，无限集有无限齐性子集。 -/
theorem pai_ramsey : ∀ (r : ℕ) (A : Set ℕ), A.Infinite → ∀ c : (Fin r → ℕ) → Bool,
    ∃ J ⊆ A, J.Infinite ∧ ∀ x y : Fin r → ℕ, StrictMono x → StrictMono y →
      (∀ i, x i ∈ J) → (∀ i, y i ∈ J) → c x = c y := by
  intro r
  induction r with
  | zero =>
    intro A hA c
    exact ⟨A, fun x hx => hx, hA, fun x y _ _ _ _ => by
      congr 1; funext i; exact i.elim0⟩
  | succ r ih =>
    intro A hA c
    -- 一步：从无限集取一点与无限子集，子集元素都更大，
    -- 且以该点开头的元组在子集上齐性。状态用无限集子类型打包。
    have step : ∀ S : {S : Set ℕ // S.Infinite},
        ∃ (a : ℕ) (S' : {S : Set ℕ // S.Infinite}),
          a ∈ S.1 ∧ S'.1 ⊆ S.1 ∧ (∀ x ∈ S'.1, a < x) ∧
          ∀ y z : Fin r → ℕ, StrictMono y → StrictMono z →
            (∀ i, y i ∈ S'.1) → (∀ i, z i ∈ S'.1) →
            c (Fin.cons a y) = c (Fin.cons a z) := by
      intro ⟨S, hS⟩
      obtain ⟨a, haS⟩ := hS.nonempty
      have hS₁ : {x ∈ S | a < x}.Infinite := by
        by_contra hfin
        rw [Set.not_infinite] at hfin
        exact hS (Set.Finite.subset (hfin.union (pai_finite_Iic a)) fun x hx => by
          by_cases h : a < x
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr (by show x ≤ a; omega))
      obtain ⟨S', hS'S, hS'inf, hhom⟩ := ih _ hS₁ (fun y => c (Fin.cons a y))
      exact ⟨a, ⟨S', hS'inf⟩, haS, fun x hx => (hS'S hx).1,
        fun x hx => (hS'S hx).2, hhom⟩
    classical
    choose aOf nextOf hstep using step
    -- 状态迭代：`st 0 = A`，`st (n+1) = nextOf (st n)`，点列 `a n = aOf (st n)`。
    let st : ℕ → {S : Set ℕ // S.Infinite} :=
      fun n => Nat.rec ⟨A, hA⟩ (fun _ S => nextOf S) n
    have hst0 : st 0 = ⟨A, hA⟩ := rfl
    have hstS : ∀ n, st (n + 1) = nextOf (st n) := fun n => rfl
    set a : ℕ → ℕ := fun n => aOf (st n) with ha_def
    have ha_mem : ∀ n, a n ∈ (st n).1 := fun n => (hstep (st n)).1
    have hsub : ∀ n, (st (n + 1)).1 ⊆ (st n).1 := fun n => (hstep (st n)).2.1
    have hgt : ∀ n, ∀ x ∈ (st (n + 1)).1, a n < x := fun n => (hstep (st n)).2.2.1
    have hhom : ∀ n, ∀ y z : Fin r → ℕ, StrictMono y → StrictMono z →
        (∀ i, y i ∈ (st (n + 1)).1) → (∀ i, z i ∈ (st (n + 1)).1) →
        c (Fin.cons (a n) y) = c (Fin.cons (a n) z) :=
      fun n => (hstep (st n)).2.2.2
    -- 递减：`m ≥ n` 时 `(st m).1 ⊆ (st n).1`。
    have hanti : ∀ {m n}, n ≤ m → (st m).1 ⊆ (st n).1 := by
      intro m n hnm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      induction k with
      | zero => exact fun x hx => by simpa using hx
      | succ k ihk =>
        exact fun x hx => (ihk (by omega)) (hsub (n + k) (by
          have : n + (k + 1) = n + k + 1 := by omega
          rw [this] at hx; exact hx))
    -- 点列严格递增：`a (n+1) ∈ st (n+1)` 故 `> a n`。
    have ha_mono : StrictMono a := by
      apply strictMono_nat_of_lt_succ
      intro n
      exact hgt n _ (ha_mem (n + 1))
    -- 每点的齐性颜色 `d n`：取 `st (n+1)` 中任一增序尾元组定值。
    have hd : ∀ n, ∃ b : Bool, ∀ y : Fin r → ℕ, StrictMono y →
        (∀ i, y i ∈ (st (n + 1)).1) → c (Fin.cons (a n) y) = b := by
      intro n
      obtain ⟨y, hy, hyA⟩ := pai_exists_strictMono_mem (st (n + 1)).2 r
      exact ⟨c (Fin.cons (a n) y), fun z hz hzA => hhom n z y hz hy hzA hyA⟩
    choose d hd using hd
    -- 鸽笼：无穷多个 `n` 同色。
    obtain ⟨b, hb⟩ : ∃ b : Bool, {n | d n = b}.Infinite := by
      by_contra h
      push Not at h
      have hf : ∀ b : Bool, {n | d n = b}.Finite := h
      exact Set.infinite_univ ((hf true).union (hf false) |>.subset fun n _ => by
        cases hd' : d n <;> simp [hd'])
    refine ⟨a '' {n | d n = b}, ?_, ?_, ?_⟩
    · rintro x ⟨n, _, rfl⟩
      exact hanti (Nat.zero_le n) (ha_mem n)
    · exact hb.image (ha_mono.injective.injOn)
    · -- 任一增序元组 `x`（值在像中）：首项 `a n`，尾项指标都 `> n`，
      -- 故尾元组落在 `st (n+1)` 中，颜色为 `d n = b`。
      have key : ∀ x : Fin (r + 1) → ℕ, StrictMono x →
          (∀ i, x i ∈ a '' {n | d n = b}) → c x = b := by
        intro x hx hxJ
        obtain ⟨n, hn, hxn⟩ := hxJ 0
        have htail : ∀ i : Fin r, (Fin.tail x) i ∈ (st (n + 1)).1 := by
          intro i
          obtain ⟨m, _, hxm⟩ := hxJ i.succ
          have hnm : n < m := by
            by_contra hle
            push Not at hle
            have h1 : x i.succ ≤ x 0 := by
              rw [← hxm, ← hxn]
              exact ha_mono.monotone hle
            have h2 : x 0 < x i.succ := hx (by
              simp [Fin.lt_def])
            omega
          show x i.succ ∈ (st (n + 1)).1
          rw [← hxm]
          exact hanti (by omega : n + 1 ≤ m) (ha_mem m)
        have hxtail : StrictMono (Fin.tail x) :=
          hx.comp (Fin.strictMono_succ)
        calc c x = c (Fin.cons (x 0) (Fin.tail x)) := by
              rw [Fin.cons_self_tail]
          _ = c (Fin.cons (a n) (Fin.tail x)) := by rw [← hxn]
          _ = d n := hd n _ hxtail htail
          _ = b := hn
      intro x y hx hy hxJ hyJ
      rw [key x hx hxJ, key y hy hyJ]

end Pai
