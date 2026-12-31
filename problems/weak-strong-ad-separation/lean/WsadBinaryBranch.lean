import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Basic

/-!
# 二进制初始段几乎不交族

形式化范围：原文 §4 第一种情形的二进制初始段构造。把可数集等同于有限
二进制序列集 `List Bool`，每条无限二进制序列 `f : ℕ → Bool` 对应其全部
有限初始段组成的集合。证明：每支无限、不同两支交有限、整族无到 `ℕ`
的单射（弱不可数）。

未做部分：§1–§3 的置换模型构造与 Dedekind 有限幂集、§4 第二种情形
（轨道上的 `O_c` 族）、§5 Pincus 转移。原文中「可数无限子集等同于有限
二进制序列集」一步在此直接以 `List Bool` 为载体，不再单独形式化等同。
-/

namespace Wsad

/-- `f` 的长 `n` 初始段。 -/
def wsad_seg (f : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map f

/-- `f` 的支：全部有限初始段。 -/
def wsad_branch (f : ℕ → Bool) : Set (List Bool) := Set.range (wsad_seg f)

/-- 几乎不交族：全部支。 -/
def wsad_fam : Set (Set (List Bool)) := Set.range wsad_branch

theorem wsad_seg_length (f : ℕ → Bool) (n : ℕ) : (wsad_seg f n).length = n := by
  simp [wsad_seg]

/-- 同长初始段相等则在该长度内逐点相等。 -/
theorem wsad_seg_eq_seg {f g : ℕ → Bool} {n : ℕ}
    (h : wsad_seg f n = wsad_seg g n) : ∀ i < n, f i = g i := by
  intro i hi
  have h1 : (wsad_seg f n)[i]? = some (f i) := by simp [wsad_seg, hi]
  have h2 : (wsad_seg g n)[i]? = some (g i) := by simp [wsad_seg, hi]
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-- 每支无限：初始段按长度两两不同。 -/
theorem wsad_branch_infinite (f : ℕ → Bool) : (wsad_branch f).Infinite := by
  apply Set.infinite_range_of_injective
  intro m n h
  have := congrArg List.length h
  rwa [wsad_seg_length, wsad_seg_length] at this

/-- 支映射单射：不同序列在首次分歧处之后初始段不同。 -/
theorem wsad_branch_injective : Function.Injective wsad_branch := by
  intro f g h
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, f k ≠ g k := by
    by_contra hc
    exact hne (funext fun k => not_not.mp (not_exists.mp hc k))
  have hmem : wsad_seg f (k + 1) ∈ wsad_branch g := by
    rw [← h]; exact ⟨k + 1, rfl⟩
  obtain ⟨m, hm⟩ := hmem
  have hlen : m = k + 1 := by
    have := congrArg List.length hm
    rwa [wsad_seg_length, wsad_seg_length] at this
  subst hlen
  exact hk (wsad_seg_eq_seg hm.symm k (Nat.lt_succ_self k))

/-- 不同两支交有限：公共初始段长度不超过首次分歧位置。 -/
theorem wsad_branch_inter_finite {f g : ℕ → Bool} (hne : f ≠ g) :
    (wsad_branch f ∩ wsad_branch g).Finite := by
  obtain ⟨k, hk⟩ : ∃ k, f k ≠ g k := by
    by_contra hc
    exact hne (funext fun k => not_not.mp (not_exists.mp hc k))
  apply Set.Finite.subset (Set.finite_le_nat k |>.image (wsad_seg f))
  rintro l ⟨⟨n, rfl⟩, m, hm⟩
  have hlen : m = n := by
    have := congrArg List.length hm
    rwa [wsad_seg_length, wsad_seg_length] at this
  rw [hlen] at hm
  refine ⟨n, ?_, rfl⟩
  by_contra hnk
  exact hk (wsad_seg_eq_seg hm.symm k (Nat.lt_of_not_le hnk))

/-- 整族无到 `ℕ` 的单射：否则复合支单射得 `(ℕ → Bool) → ℕ` 单射，
与 Cantor 对角线矛盾。 -/
theorem wsad_fam_no_injection :
    ¬ ∃ ι : wsad_fam → ℕ, Function.Injective ι := by
  rintro ⟨ι, hι⟩
  -- 复合单射 e : (ℕ → Bool) → ℕ
  set e : (ℕ → Bool) → ℕ := fun f => ι ⟨wsad_branch f, f, rfl⟩ with he
  have he_inj : Function.Injective e := by
    intro f g h
    apply wsad_branch_injective
    exact congrArg Subtype.val (hι h)
  -- Cantor 对角线：d 在第 n 位与 invFun e n 的第 n 位相反
  set d : ℕ → Bool := fun n => !(Function.invFun e n n) with hd
  have hde : Function.invFun e (e d) = d :=
    Function.leftInverse_invFun he_inj d
  have := congrFun hde (e d)
  simp [hd] at this

/-- 主定理（原文 §4 第一种情形）：`List Bool` 上存在弱不可数几乎不交族，
即每元无限、两两交有限、且无到 `ℕ` 的单射。 -/
theorem wsad_exists_weakly_uncountable_ad_family :
    ∃ A : Set (Set (List Bool)),
      (∀ a ∈ A, a.Infinite) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a ∩ b).Finite) ∧
      ¬ ∃ ι : A → ℕ, Function.Injective ι := by
  refine ⟨wsad_fam, ?_, ?_, wsad_fam_no_injection⟩
  · rintro a ⟨f, rfl⟩
    exact wsad_branch_infinite f
  · rintro a ⟨f, rfl⟩ b ⟨g, rfl⟩ hab
    exact wsad_branch_inter_finite (fun h => hab (by rw [h]))

end Wsad
