import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Common
import Mathlib.Tactic.Push

/-!
# PAI 非极小不可分辨型：§2 的二进有界理想与超滤子

形式化范围（原文 `PaperProof.md` §2 核心引理）：
二进块 `D_k = [2^k, 2^(k+1))`，`J` 为在每块中元素个数一致有界的集合类。
证 `J` 是真理想（向下封闭、有限并封闭、含一切有限集、不含 `ℕ`），
故对偶滤子可扩为超滤子 `U` 且 `U ∩ J = ∅`；每个 `A ∈ U` 同时含
close pair `0 < a < b < 2a` 与 far pair `0 < c < d`、`2c < d`。

与原文的编码差异：原文在可数布尔代数 `B`（参数自由算术可定义集）上取超滤子；
此处在全体子集上取，限制到 `B` 即原文的 `U`，结论只强不弱。
型 `p(x)` 构造见 `PaiType`，§3 紧致性/Ramsey 与 §4 极小性见 `PaiMain`，
整题主定理 `Pai.pai_main`。
-/

namespace Pai

/-- 二进块 `D_k = [2^k, 2^(k+1))`。 -/
def pai_D (k : ℕ) : Set ℕ := Set.Ico (2 ^ k) (2 ^ (k + 1))

/-- dyadically bounded：与每块交的基数有一致上界。 -/
def pai_J (A : Set ℕ) : Prop := ∃ C, ∀ k, (A ∩ pai_D k).ncard ≤ C

/-- 向下封闭。 -/
theorem pai_J_subset {A B : Set ℕ} (h : A ⊆ B) (hB : pai_J B) : pai_J A := by
  obtain ⟨C, hC⟩ := hB
  exact ⟨C, fun k => le_trans
    (Set.ncard_le_ncard (Set.inter_subset_inter_left _ h) ((Set.finite_Ico _ _).subset Set.inter_subset_right)) (hC k)⟩

/-- 有限并封闭：界相加。 -/
theorem pai_J_union {A B : Set ℕ} (hA : pai_J A) (hB : pai_J B) : pai_J (A ∪ B) := by
  obtain ⟨C, hC⟩ := hA; obtain ⟨E, hE⟩ := hB
  refine ⟨C + E, fun k => ?_⟩
  rw [Set.union_inter_distrib_right]
  exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add (hC k) (hE k))

/-- 有限集在 `J` 中：界取自身基数。 -/
theorem pai_J_of_finite {A : Set ℕ} (h : A.Finite) : pai_J A :=
  ⟨A.ncard, fun _k => Set.ncard_le_ncard Set.inter_subset_left h⟩

/-- `ℕ ∉ J`：`|D_k| = 2^k` 无界。 -/
theorem pai_not_J_univ : ¬ pai_J Set.univ := by
  rintro ⟨C, hC⟩
  have h := hC (C + 1)
  rw [Set.univ_inter] at h
  have hcard : (pai_D (C + 1)).ncard = 2 ^ (C + 1) := by
    simp [pai_D, ← Finset.coe_Ico, Nat.card_Ico, pow_succ]
    omega
  rw [hcard] at h
  have h2 : C + 1 ≤ 2 ^ (C + 1) := Nat.lt_two_pow_self.le
  omega

/-- `J` 的对偶滤子：补集在 `J` 中的集合。 -/
def pai_F : Filter ℕ where
  sets := {s | pai_J sᶜ}
  univ_sets := by simpa using pai_J_of_finite Set.finite_empty
  sets_of_superset := fun hs hst =>
    pai_J_subset (Set.compl_subset_compl.mpr hst) hs
  inter_sets := fun {x y} hs ht => by
    show pai_J (x ∩ y)ᶜ
    rw [Set.compl_inter]; exact pai_J_union hs ht

/-- 对偶滤子是真滤子：`∅ ∉ pai_F` 因 `ℕ ∉ J`。 -/
instance : pai_F.NeBot := ⟨fun h => pai_not_J_univ (by
  have he : (∅ : Set ℕ) ∈ pai_F := h.symm ▸ Filter.empty_mem_iff_bot.mpr rfl
  simpa [pai_F] using he)⟩

/-- 核心：存在超滤子避开 `J`，每成员同时含 close pair 与 far pair。 -/
theorem pai_exists_ultrafilter :
    ∃ U : Ultrafilter ℕ, ∀ A ∈ U, ¬ pai_J A ∧
      (∃ a b, a ∈ A ∧ b ∈ A ∧ 0 < a ∧ a < b ∧ b < 2 * a) ∧
      (∃ c d, c ∈ A ∧ d ∈ A ∧ 0 < c ∧ c < d ∧ 2 * c < d) := by
  obtain ⟨U, hU⟩ := Filter.exists_ultrafilter_le pai_F
  refine ⟨U, fun A hA => ?_⟩
  -- `A ∈ U` 蕴含 `A ∉ J`：否则 `Aᶜ ∈ pai_F ⊆ U`，与 `A` 交空。
  have hJ : ¬ pai_J A := by
    intro h
    have hc : Aᶜ ∈ U := hU (by simpa [pai_F] using h)
    have : (∅ : Set ℕ) ∈ U := by
      have := U.inter_mem hA hc; rwa [Set.inter_compl_self] at this
    exact U.neBot.ne (Filter.empty_mem_iff_bot.mp this)
  refine ⟨hJ, ?_, ?_⟩
  · -- close pair：界取 1，某块含两点，块内即 `b < 2^(k+1) ≤ 2a`。
    by_contra hcon
    push Not at hcon
    apply hJ
    refine ⟨1, fun k => ?_⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff ((Set.finite_Ico _ _).subset Set.inter_subset_right)).mp hgt
    obtain ⟨hxA, hxD⟩ := hx; obtain ⟨hyA, hyD⟩ := hy
    obtain ⟨hx1, hx2⟩ : 2 ^ k ≤ x ∧ x < 2 ^ (k + 1) := hxD
    obtain ⟨hy1, hy2⟩ : 2 ^ k ≤ y ∧ y < 2 ^ (k + 1) := hyD
    rcases lt_trichotomy x y with h | h | h
    · exact absurd (hcon x y hxA hyA (lt_of_lt_of_le (pow_pos Nat.zero_lt_two k) hx1) h) (by
        rw [pow_succ] at hy2; omega)
    · exact hxy h
    · exact absurd (hcon y x hyA hxA (lt_of_lt_of_le (pow_pos Nat.zero_lt_two k) hy1) h) (by
        rw [pow_succ] at hx2; omega)
  · -- far pair：`A` 无限（有限则在 `J` 中），故无界。
    have hinf : A.Infinite := fun hfin => hJ (pai_J_of_finite hfin)
    obtain ⟨c, hcA, hc⟩ := hinf.exists_gt 0
    obtain ⟨d, hdA, hd⟩ := hinf.exists_gt (2 * c)
    exact ⟨c, d, hcA, hdA, hc, by omega, hd⟩

end Pai
