/-
  理想化 Miller 零集：non*(K) ≥ ℵ₁ 的对角论证（抽象版）。

  原文：problems/idealized-miller-null/paper/SoleckiSummableJoin.md §2 下界。
  原文在可数集 Ω 上取正权重 w（每个正阈值之上只有有限多个点），
  K 为可和理想 {B : ∑_{V∈B} w(V) < ∞}，断言任一可数无穷子集族
  都被单个 K 的成员无穷多次相交，从而 non*(I) ≥ ℵ₁（K ⊆ I）。

  本文件只形式化这一步对角论证的抽象版：载体 X 任意，
  权重 w : X → ℝ 非负且每个正阈值之上的点只有有限多个；
  可数族以序列 A : ℕ → Set X（每项无穷）给出。
  结论：存在 D ⊆ X，w 在 D 上可和，且 D 与每个 A n 的交都无穷；
  推论：不存在可数族见证 non*，即 non*(K) ≥ ℵ₁ 的抽象表述。

  未做：§1 中 Ω、Solecki 理想 S 与权重 w 的具体构造、I = S ∨ K 的
  Fσ 性与真性；§2 上界（Borel–Cantelli 选子集）；§3 可数测试版本
  与随机实数模型。K ⊆ I 故下界传到 I 这一步亦未形式化。
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Encodable.Basic

namespace Imn

variable {X : Type*} {w : X → ℝ}

/-- 可和理想 K 的成员资格：权重在 D 上可和。 -/
def imn_mem (w : X → ℝ) (D : Set X) : Prop :=
  Summable fun x : D => w x

/-- 权重趋于零：每个正阈值之上的点只有有限多个（原文 §1 的关键性质）。 -/
def imn_vanish (w : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → {x | ε ≤ w x}.Finite

/-- 对角论证（原文 §2 下界）：可数个无穷集被单个可和集逐个无穷相交。

    路线与原文一致：把族成员排成每项出现无穷多次的序列
    （第 r 步处理编码 r 的第一分量对应的 A），第 r 步从该无穷集中取一个新点，
    权重至多 2^{-r}——可能的障碍只有已取的有限多个点与
    权重超过 2^{-r} 的有限多个点。所取点集总权重 ≤ ∑ 2^{-r} < ∞，
    且与每个 A n 交无穷。 -/
theorem imn_exists_mem_inter_infinite
    (hw₀ : ∀ x, 0 ≤ w x) (hw : imn_vanish w)
    (A : ℕ → Set X) (hA : ∀ n, (A n).Infinite) :
    ∃ D : Set X, imn_mem w D ∧ ∀ n, (D ∩ A n).Infinite := by
  classical
  -- 每一步的可选点：避开已取的有限集 t，权重至多 2^{-r}。
  have hex : ∀ (t : Finset X) (r : ℕ), ∃ x,
      x ∈ A ((Encodable.decode (α := ℕ × ℕ) r).getD (0, 0)).1 ∧ x ∉ t ∧ w x ≤ (1 / 2 : ℝ) ^ r := by
    intro t r
    have hheavy : {x | (1 / 2 : ℝ) ^ r ≤ w x}.Finite :=
      hw _ (by positivity)
    obtain ⟨x, hxA, hx⟩ := (hA _).exists_notMem_finset (t ∪ hheavy.toFinset)
    refine ⟨x, hxA, fun h => hx (Finset.mem_union_left _ h), ?_⟩
    by_contra hgt
    exact hx (Finset.mem_union_right _ (by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact le_of_not_ge hgt))
  choose f hf using hex
  -- 已取点集的递归：s r 为前 r 步取走的点。
  set s : ℕ → Finset X := fun r =>
    Nat.rec (motive := fun _ => Finset X) ∅ (fun r t => insert (f t r) t) r with hs
  have hs_succ : ∀ r, s (r + 1) = insert (f (s r) r) (s r) := fun r => rfl
  -- 第 r 步取的点。
  set p : ℕ → X := fun r => f (s r) r with hp
  have hp_spec : ∀ r, p r ∈ A ((Encodable.decode (α := ℕ × ℕ) r).getD (0, 0)).1 ∧ p r ∉ s r ∧
      w (p r) ≤ (1 / 2 : ℝ) ^ r := fun r => hf (s r) r
  have hs_mono : ∀ i j, i ≤ j → s i ⊆ s j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ j _ ih =>
      exact ih.trans (by rw [hs_succ]; exact Finset.subset_insert _ _)
  -- 各步取点两两不同：第 i 步的点在 s (i+1) 里，第 j > i 步避开 s j ⊇ s (i+1)。
  have hp_inj : Function.Injective p := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exfalso
      have hmem : p i ∈ s j :=
        hs_mono (i + 1) j h (by rw [hs_succ]; exact Finset.mem_insert_self _ _)
      exact (hp_spec j).2.1 (hij ▸ hmem)
    · exact h
    · exfalso
      have hmem : p j ∈ s i :=
        hs_mono (j + 1) i h (by rw [hs_succ]; exact Finset.mem_insert_self _ _)
      exact (hp_spec i).2.1 (hij ▸ hmem)
  refine ⟨Set.range p, ?_, ?_⟩
  · -- 总权重被 ∑ 2^{-r} 控制，故可和。
    rw [imn_mem, ← (Equiv.ofInjective p hp_inj).summable_iff]
    exact Summable.of_nonneg_of_le (fun r => hw₀ (p r))
      (fun r => (hp_spec r).2.2) summable_geometric_two
  · -- 固定 n，点 p (encode (n, k))（k 任意）都在 A n 里且两两不同。
    intro n
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective
      (f := fun k => p (Encodable.encode (α := ℕ × ℕ) (n, k))) ?_)
    · rintro _ ⟨k, rfl⟩
      refine ⟨⟨Encodable.encode (α := ℕ × ℕ) (n, k), rfl⟩, ?_⟩
      have h := (hp_spec (Encodable.encode (α := ℕ × ℕ) (n, k))).1
      rwa [Encodable.encodek] at h
    · intro k k' h
      have h2 := Encodable.encode_injective (hp_inj h)
      exact congrArg Prod.snd h2

/-- 推论：不存在可数族见证 non*(K)，即 non*(K) ≥ ℵ₁（抽象版）。
    若可数族 A 的每项无穷，则有 K 的成员与每项交无穷，
    故 A 不是「每个 K 成员与某项交有限」的见证族。 -/
theorem imn_no_countable_witness
    (hw₀ : ∀ x, 0 ≤ w x) (hw : imn_vanish w)
    (A : ℕ → Set X) (hA : ∀ n, (A n).Infinite) :
    ¬ ∀ D : Set X, imn_mem w D → ∃ n, (D ∩ A n).Finite := by
  intro h
  obtain ⟨D, hD, hinf⟩ := imn_exists_mem_inter_infinite hw₀ hw A hA
  obtain ⟨n, hn⟩ := h D hD
  exact hinf n hn

end Imn
