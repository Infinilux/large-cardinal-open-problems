import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Encodable.Pi

/-!
# slalom 族转一致族（原文 §3 类别一致性转换）

形式化范围：原文 §3 第一段的组合转换。设 `g : ℕ → ℕ` 处处为正（原文
把宽度界逐点增大到至少 1），`S α` 是一族 slalom，`|S α n| ≤ g n`，且
每个 `h : ℕ → ℕ` 被某个 `S α` 无穷多次命中（原文由 (3) 及超滤子非主
得到）。则存在一族函数 `x α : ℕ → ℕ`，使每个 `f : ℕ → ℕ` 与某个
`x α` 在无穷多坐标上一致。指标类型 `ι` 任意，原文 `α < ω₁` 为特例。

证明完全按原文路线：把 `ℕ` 分成 successive 区间 `I_n`，长 `g n`；固定
编码 `e_n : (Fin (g n) → ℕ) → ℕ`（取 Mathlib 的 `Encodable.encode`，
单射且可解码，原文取双射，此处只需单射与左逆）；`S α n` 的成员按
递增序列表，第 `j` 个成员解码后在 `I_n` 的第 `j` 个位置写入其第 `j`
个坐标，未用位置填 0。给定 `f`，把其各块编码成 `h n = e_n (f ↾ I_n)`，
命中 `n` 给出 `I_n` 内一个与 `f` 一致的位置，不同块位置不同，故一致
坐标无穷多。

未做部分：§1 初等链构造、§2 超幂同构运输得到 (3)、Bartoszyński 的
`non(M)` 刻画及由此得 `non(M) ≤ ℵ₁`、弱局部化与零测覆盖
（`c^exists`、`cov(N)`）、§4–§7。
-/

namespace Ks

/-- 区间 `I_n` 的左端点：`I_n = [ks_a g n, ks_a g n + g n)`。 -/
def ks_a (g : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, g i

lemma ks_a_succ (g : ℕ → ℕ) (n : ℕ) : ks_a g (n + 1) = ks_a g n + g n :=
  Finset.sum_range_succ _ _

lemma ks_a_strictMono {g : ℕ → ℕ} (hg : ∀ n, 0 < g n) : StrictMono (ks_a g) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [ks_a_succ]; have := hg n; omega

lemma ks_le_a {g : ℕ → ℕ} (hg : ∀ n, 0 < g n) (n : ℕ) : n ≤ ks_a g n := by
  induction n with
  | zero => simp [ks_a]
  | succ n ih => rw [ks_a_succ]; have := hg n; omega

/-- 每坐标恰落入某个区间 `I_n`。 -/
lemma ks_exists_repr {g : ℕ → ℕ} (hg : ∀ n, 0 < g n) (m : ℕ) :
    ∃ n j, j < g n ∧ m = ks_a g n + j := by
  have hex : ∃ n, m < ks_a g n := ⟨m + 1, by have := ks_le_a hg (m + 1); omega⟩
  have hn₀ := Nat.find_spec hex
  have hmin : ∀ k, k < Nat.find hex → ¬ m < ks_a g k :=
    fun k hk => Nat.find_min hex hk
  generalize Nat.find hex = n₀ at hn₀ hmin
  have h0 : n₀ ≠ 0 := by rintro rfl; simp [ks_a] at hn₀
  obtain ⟨n, rfl⟩ : ∃ n, n₀ = n + 1 := ⟨n₀ - 1, by omega⟩
  have hle : ks_a g n ≤ m := by
    by_contra h
    exact hmin n (by omega) (by omega)
  refine ⟨n, m - ks_a g n, ?_, by omega⟩
  rw [ks_a_succ] at hn₀; omega

/-- 区间表示唯一：不同块不交。 -/
lemma ks_repr_unique {g : ℕ → ℕ} (hg : ∀ n, 0 < g n) {n n' j j' : ℕ}
    (hj : j < g n) (hj' : j' < g n')
    (h : ks_a g n + j = ks_a g n' + j') : n = n' ∧ j = j' := by
  have hsm := (ks_a_strictMono hg).monotone
  rcases lt_trichotomy n n' with hlt | heq | hgt
  · have h1 := hsm hlt; rw [ks_a_succ] at h1; omega
  · subst heq; exact ⟨rfl, by omega⟩
  · have h1 := hsm hgt; rw [ks_a_succ] at h1; omega

/-- 编码 `e_k` 的解码：第 `j` 个坐标（`j ≥ k` 时填 0，不会用到）。 -/
def ks_dec (k c j : ℕ) : ℕ :=
  if h : j < k then (Encodable.decode (α := Fin k → ℕ) c).getD 0 ⟨j, h⟩ else 0

lemma ks_dec_encode {k : ℕ} (t : Fin k → ℕ) (j : ℕ) (hj : j < k) :
    ks_dec k (Encodable.encode t) j = t ⟨j, hj⟩ := by
  simp [ks_dec, hj, Encodable.encodek]

/-- `S α n` 递增列表的第 `j` 个成员（越界填 0）。 -/
def ks_s {ι : Type*} (S : ι → ℕ → Finset ℕ) (α : ι) (n j : ℕ) : ℕ :=
  ((S α n).sort (· ≤ ·)).getD j 0

/-- `S α n` 的每个成员都出现在列表的某个位置 `j < |S α n|`。 -/
lemma ks_s_exists {ι : Type*} {S : ι → ℕ → Finset ℕ} {α : ι} {n a : ℕ}
    (ha : a ∈ S α n) : ∃ j < (S α n).card, ks_s S α n j = a := by
  have hmem : a ∈ (S α n).sort (· ≤ ·) := ((S α n).mem_sort (· ≤ ·)).mpr ha
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨j, by rwa [Finset.length_sort] at hj, ?_⟩
  simp [ks_s, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hget]

/-- `x α` 在区间 `I_n` 第 `j` 个位置的值：第 `j` 个成员解码的第 `j`
坐标；`j ≥ |S α n|` 的未用位置填 0。 -/
def ks_val {ι : Type*} (g : ℕ → ℕ) (S : ι → ℕ → Finset ℕ) (α : ι) (n j : ℕ) : ℕ :=
  if j < (S α n).card then ks_dec (g n) (ks_s S α n j) j else 0

/-- 主定理（§3 转换）：宽 `≤ g n` 的 slalom 族无穷多次命中每个编码
函数，则有一族函数与每个 `f` 无穷多次一致。 -/
theorem ks_exists_agree_family {ι : Type*} {g : ℕ → ℕ} (hg : ∀ n, 0 < g n)
    {S : ι → ℕ → Finset ℕ} (hcard : ∀ α n, (S α n).card ≤ g n)
    (hhit : ∀ h : ℕ → ℕ, ∃ α, {n | h n ∈ S α n}.Infinite) :
    ∃ x : ι → ℕ → ℕ, ∀ f : ℕ → ℕ, ∃ α, {m | x α m = f m}.Infinite := by
  -- `x α` 逐点由所在区间与位置决定，表示唯一使规格自洽
  have hspec : ∀ α m, ∃ v, ∀ n j, j < g n → m = ks_a g n + j →
      v = ks_val g S α n j := by
    intro α m
    obtain ⟨n, j, hj, rfl⟩ := ks_exists_repr hg m
    refine ⟨ks_val g S α n j, fun n' j' hj' h => ?_⟩
    obtain ⟨rfl, rfl⟩ := ks_repr_unique hg hj hj' h
    rfl
  choose x hx using hspec
  refine ⟨x, fun f => ?_⟩
  -- 把 `f` 的各块编码，取命中无穷多次的 `α`
  obtain ⟨α, hα⟩ := hhit
    (fun n => Encodable.encode (fun j : Fin (g n) => f (ks_a g n + j)))
  -- 每块选命中成员的列表位置 `j n`（未命中时取 0）
  have hj : ∀ n, ∃ j, j < g n ∧
      (Encodable.encode (fun j : Fin (g n) => f (ks_a g n + j)) ∈ S α n →
        j < (S α n).card ∧
        ks_s S α n j =
          Encodable.encode (fun j : Fin (g n) => f (ks_a g n + j))) := by
    intro n
    by_cases hn :
        Encodable.encode (fun j : Fin (g n) => f (ks_a g n + j)) ∈ S α n
    · obtain ⟨j, hjc, hjs⟩ := ks_s_exists hn
      exact ⟨j, lt_of_lt_of_le hjc (hcard α n), fun _ => ⟨hjc, hjs⟩⟩
    · exact ⟨0, hg n, fun h => absurd h hn⟩
  choose j hjg hjhit using hj
  refine ⟨α, ?_⟩
  -- 命中块 `n` 给出一致位置 `ks_a g n + j n`，该映射单射
  have hφ : Function.Injective (fun n => ks_a g n + j n) :=
    fun n n' h => (ks_repr_unique hg (hjg n) (hjg n') h).1
  refine Set.Infinite.mono ?_ (hα.image hφ.injOn)
  rintro m ⟨n, hn, rfl⟩
  obtain ⟨hjc, hjs⟩ := hjhit n hn
  show x α (ks_a g n + j n) = f (ks_a g n + j n)
  rw [hx α _ n (j n) (hjg n) rfl]
  simp [ks_val, hjc, hjs, ks_dec_encode _ _ (hjg n)]

end Ks
