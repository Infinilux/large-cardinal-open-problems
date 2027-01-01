/-
整题完整形式化：problems/bounded-finitely-periodic-free-extension
（有界有限周期置换群的自由扩张，Mejak–Schrittesser Q4.7 的否定回答）。

覆盖范围（原文 PaperProof.md）：
- §1：Per 有限的初等后果、K_n 对称/单调/覆盖最终有界群、坐标像有限；
  逆向：被坐标像有限的集合列覆盖的群最终有界（原文以紧集 K_σ 表述，
  这里取其实际用到的坐标像有限性；点态拓扑紧性本身不形式化）。
- §2 主定理：最终有界的有限周期群 G 有 h 使每个既约词
  （非平凡 G 字母与 h^±1 交替、循环既约）像的周期点集有限，
  从而典范映射 G*ℤ→S_∞ 单射（Mathlib 无群自由积，既约词即正规形）、
  像有限周期且真包含 G。
- §3：不存在最终有界（特别地可数、σ-紧意义下坐标像有限覆盖）的极大
  有限周期群；𝔞_fp ≥ 𝔟（基数不变量以 sInf 编码）；有界生成族生成的群
  最终有界（§3 第三条迭代的关键步）。
- §3 第三条（𝔟 个生成元自由积的超限迭代组装）在
  BfpIteration1/2.lean 与 BfpIteration.lean（bfp_free_extension_b）。
  §4 为新颖性/范围核查，无数学结论。
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Order

namespace Bfp

open Filter

/-- 置换的周期点集 Per(g)。 -/
def bfp_Per (g : Equiv.Perm ℕ) : Set ℕ :=
  {u | ∃ k : ℕ, 1 ≤ k ∧ (g ^ k) u = u}

/-- Per 有限 ⇒ 不动点有限。 -/
theorem bfp_finite_fixed {g : Equiv.Perm ℕ} (h : (bfp_Per g).Finite) :
    {u | g u = u}.Finite :=
  h.subset (fun u hu => ⟨1, le_refl 1, by rw [pow_one]; exact hu⟩)

/-- Per 有限 ⇒ 正幂不为恒等（非平凡元无限阶）。 -/
theorem bfp_pow_ne_one {g : Equiv.Perm ℕ} (h : (bfp_Per g).Finite)
    {m : ℕ} (hm : 1 ≤ m) : g ^ m ≠ 1 := by
  intro hp
  have : bfp_Per g = Set.univ :=
    Set.eq_univ_of_forall (fun u => ⟨m, hm, by rw [hp]; rfl⟩)
  rw [this] at h
  exact Set.infinite_univ h

/-- §1 的覆盖集 K_n。 -/
def bfp_K (d : ℕ → ℕ) (n : ℕ) : Set (Equiv.Perm ℕ) :=
  {g | ∀ j, max (g j) (g⁻¹ j) ≤ d j + n}

theorem bfp_inv_mem_K {d : ℕ → ℕ} {n : ℕ} {g : Equiv.Perm ℕ}
    (hg : g ∈ bfp_K d n) : g⁻¹ ∈ bfp_K d n := by
  intro j
  have h := hg j
  rwa [inv_inv, max_comm]

theorem bfp_K_mono (d : ℕ → ℕ) : Monotone (bfp_K d) :=
  fun _ _ hnm _ hg j => le_trans (hg j) (by omega)

/-- d 处处大于恒等时 1 ∈ K_n（原文把恒等元添入 K_n）。 -/
theorem bfp_one_mem_K {d : ℕ → ℕ} (hd : ∀ j, j < d j) (n : ℕ) :
    (1 : Equiv.Perm ℕ) ∈ bfp_K d n := by
  intro j
  have hdj := hd j
  simp only [Equiv.Perm.coe_one, id_eq, inv_one, max_self]
  omega

/-- K_n 在有限坐标集上的像有限（原文由紧性推出，这里直接由界推出）。 -/
theorem bfp_finite_image_K (d : ℕ → ℕ) (n : ℕ) {F : Set ℕ} (hF : F.Finite) :
    {x | ∃ g ∈ bfp_K d n, ∃ a ∈ F, g a = x}.Finite := by
  have h1 : ∀ a : ℕ, {x | ∃ g ∈ bfp_K d n, g a = x}.Finite := by
    intro a
    apply Set.Finite.subset (Finset.finite_toSet (Finset.range (d a + n + 1)))
    rintro x ⟨g, hg, rfl⟩
    simp only [Finset.coe_range, Set.mem_Iio]
    have := le_trans (le_max_left _ _) (hg a)
    omega
  have heq : {x | ∃ g ∈ bfp_K d n, ∃ a ∈ F, g a = x}
      = ⋃ a ∈ F, {x | ∃ g ∈ bfp_K d n, g a = x} := by
    ext x
    constructor
    · rintro ⟨g, hg, a, haF, rfl⟩
      exact Set.mem_biUnion haF ⟨g, hg, rfl⟩
    · intro hx
      obtain ⟨a, haF, g, hg, rfl⟩ := by
        simpa only [Set.mem_iUnion, exists_prop] using hx
      exact ⟨g, hg, a, haF, rfl⟩
  rw [heq]
  exact hF.biUnion (fun a _ => h1 a)

/-- 最终有界：存在 d 使每个 g∈G 最终 g j < d j。 -/
def bfp_Bounded (G : Subgroup (Equiv.Perm ℕ)) : Prop :=
  ∃ d : ℕ → ℕ, ∀ g ∈ G, ∀ᶠ j in cofinite, g j < d j

/-- 有限周期：每个非平凡元 Per 有限。 -/
def bfp_Fp (G : Subgroup (Equiv.Perm ℕ)) : Prop :=
  ∀ g ∈ G, g ≠ 1 → (bfp_Per g).Finite

/-- §1 覆盖：最终有界群含于 ⋃ n, K_n（d 可放大为处处 > 恒等）。 -/
theorem bfp_exists_mem_K {d : ℕ → ℕ} {G : Subgroup (Equiv.Perm ℕ)}
    (hG : ∀ g ∈ G, ∀ᶠ j in cofinite, g j < d j)
    {g : Equiv.Perm ℕ} (hg : g ∈ G) : ∃ n, g ∈ bfp_K d n := by
  have h1 : {j | ¬ g j < d j}.Finite := eventually_cofinite.mp (hG g hg)
  have h2 : {j | ¬ g⁻¹ j < d j}.Finite :=
    eventually_cofinite.mp (hG g⁻¹ (G.inv_mem hg))
  refine ⟨(h1.union h2).toFinset.sup (fun j => max (g j) (g⁻¹ j)), fun j => ?_⟩
  by_cases hj : j ∈ {j | ¬ g j < d j} ∪ {j | ¬ g⁻¹ j < d j}
  · have hle : max (g j) (g⁻¹ j)
        ≤ (h1.union h2).toFinset.sup (fun j => max (g j) (g⁻¹ j)) :=
      Finset.le_sup (f := fun j => max (g j) (g⁻¹ j)) ((h1.union h2).mem_toFinset.mpr hj)
    omega
  · simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hj
    have hlt : max (g j) (g⁻¹ j) < d j := max_lt hj.1 hj.2
    omega

/-- §1 逆向：被坐标像有限的集合列覆盖的群最终有界
（原文：含于环境 K_σ 集 ⟺ 最终有界；紧集坐标像有限）。 -/
theorem bfp_bounded_of_cover {G : Subgroup (Equiv.Perm ℕ)}
    {L : ℕ → Set (Equiv.Perm ℕ)}
    (hcov : ∀ g ∈ G, ∃ n, g ∈ L n)
    (hfin : ∀ n a, {x | ∃ g ∈ L n, g a = x}.Finite) :
    bfp_Bounded G := by
  -- d j = 1 + max{g j : g ∈ L_i, i ≤ j}
  classical
  set S : ℕ → Finset ℕ := fun j =>
    (Finset.range (j + 1)).biUnion (fun i => (hfin i j).toFinset) with hS
  refine ⟨fun j => (S j).sup id + 1, fun g hg => ?_⟩
  obtain ⟨n, hn⟩ := hcov g hg
  filter_upwards [Nat.cofinite_eq_atTop ▸ eventually_ge_atTop n] with j hj
  have hmem : g j ∈ S j := by
    simp only [hS, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨n, by omega, (hfin n j).mem_toFinset.mpr ⟨g, hn, rfl⟩⟩
  have hle := Finset.le_sup (f := id) hmem
  simp only [id_eq] at hle
  exact Nat.lt_succ_of_le hle

/-- 可数群最终有界（对角界 d j = 1 + max_{i≤j} g_i j）。 -/
theorem bfp_bounded_of_countable {G : Subgroup (Equiv.Perm ℕ)}
    [Countable G] : bfp_Bounded G := by
  obtain ⟨f, hf⟩ := exists_surjective_nat G
  refine ⟨fun j => (Finset.range (j + 1)).sup (fun i => (f i : Equiv.Perm ℕ) j) + 1,
    fun g hg => ?_⟩
  obtain ⟨n, hn⟩ := hf ⟨g, hg⟩
  filter_upwards [Nat.cofinite_eq_atTop ▸ eventually_ge_atTop n] with j hj
  have hle : (f n : Equiv.Perm ℕ) j
      ≤ (Finset.range (j + 1)).sup (fun i => (f i : Equiv.Perm ℕ) j) :=
    Finset.le_sup (f := fun i => (f i : Equiv.Perm ℕ) j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hgn : (f n : Equiv.Perm ℕ) = g := by
    have := congrArg (fun x : G => (x : Equiv.Perm ℕ)) hn
    simpa using this
  rw [← hgn]
  exact Nat.lt_succ_of_le hle

/-! ## §2 构造：逐边插入的有限部分双射 -/

/-- 有限集的最小缺失元。 -/
def bfp_leastMissing (s : Finset ℕ) : ℕ :=
  Nat.find (p := fun x => x ∉ s) ⟨s.sup id + 1, by
    intro hmem
    have hle := Finset.le_sup (f := id) hmem
    simp only [id_eq] at hle
    omega⟩

theorem bfp_leastMissing_not_mem (s : Finset ℕ) :
    bfp_leastMissing s ∉ s :=
  Nat.find_spec (p := fun x => x ∉ s) _

theorem bfp_mem_of_lt_leastMissing {s : Finset ℕ} {y : ℕ}
    (h : y < bfp_leastMissing s) : y ∈ s := by
  by_contra hy
  exact Nat.find_min (p := fun x => x ∉ s) _ h hy

/-- 第 n 步的 a_n：偶步取最小缺失定义域点，奇步取最小缺失值域点。 -/
def bfp_a (n : ℕ) (s : Finset ℕ × Finset ℕ) : ℕ :=
  bfp_leastMissing (if Even n then s.1 else s.2)

/-- 第 n 步的新鲜端点 b_n：大于排除集 K_n[D∪{a_n}] 的一切元
（其中元形如 g v ≤ d v + n），取 sup+1 显式给出。 -/
def bfp_b (d : ℕ → ℕ) (n : ℕ) (s : Finset ℕ × Finset ℕ) : ℕ :=
  (insert (bfp_a n s) (s.1 ∪ s.2)).sup (fun v => d v + n) + 1

/-- 第 n 条边的定义域端点 x_n 与值域端点 y_n，{x_n,y_n}={a_n,b_n}。 -/
def bfp_x (d : ℕ → ℕ) (n : ℕ) (s : Finset ℕ × Finset ℕ) : ℕ :=
  if Even n then bfp_a n s else bfp_b d n s

def bfp_y (d : ℕ → ℕ) (n : ℕ) (s : Finset ℕ × Finset ℕ) : ℕ :=
  if Even n then bfp_b d n s else bfp_a n s

def bfp_step (d : ℕ → ℕ) (n : ℕ) (s : Finset ℕ × Finset ℕ) :
    Finset ℕ × Finset ℕ :=
  (insert (bfp_x d n s) s.1, insert (bfp_y d n s) s.2)

/-- 状态递推：(dom p_n, ran p_n)。 -/
def bfp_state (d : ℕ → ℕ) : ℕ → Finset ℕ × Finset ℕ
  | 0 => (∅, ∅)
  | n + 1 => bfp_step d n (bfp_state d n)

section Construction

variable {d : ℕ → ℕ}

/-- 记号层：A n = a_n，B n = b_n，X n = x_n，Y n = y_n。 -/
def bfp_A (d : ℕ → ℕ) (n : ℕ) : ℕ := bfp_a n (bfp_state d n)
def bfp_B (d : ℕ → ℕ) (n : ℕ) : ℕ := bfp_b d n (bfp_state d n)
def bfp_X (d : ℕ → ℕ) (n : ℕ) : ℕ := bfp_x d n (bfp_state d n)
def bfp_Y (d : ℕ → ℕ) (n : ℕ) : ℕ := bfp_y d n (bfp_state d n)
def bfp_Dom (d : ℕ → ℕ) (n : ℕ) : Finset ℕ := (bfp_state d n).1
def bfp_Ran (d : ℕ → ℕ) (n : ℕ) : Finset ℕ := (bfp_state d n).2
def bfp_D (d : ℕ → ℕ) (n : ℕ) : Finset ℕ := bfp_Dom d n ∪ bfp_Ran d n

theorem bfp_Dom_succ (n : ℕ) :
    bfp_Dom d (n + 1) = insert (bfp_X d n) (bfp_Dom d n) := rfl

theorem bfp_Ran_succ (n : ℕ) :
    bfp_Ran d (n + 1) = insert (bfp_Y d n) (bfp_Ran d n) := rfl

theorem bfp_Dom_mono : Monotone (bfp_Dom d) :=
  monotone_nat_of_le_succ (fun n => by
    rw [bfp_Dom_succ]; exact Finset.subset_insert _ _)

theorem bfp_Ran_mono : Monotone (bfp_Ran d) :=
  monotone_nat_of_le_succ (fun n => by
    rw [bfp_Ran_succ]; exact Finset.subset_insert _ _)

theorem bfp_D_mono : Monotone (bfp_D d) :=
  fun _ _ h => Finset.union_subset_union (bfp_Dom_mono h) (bfp_Ran_mono h)

/-- b_n 大于 D_n ∪ {a_n} 中每元的 d v + n。 -/
theorem bfp_B_gt {n : ℕ} {v : ℕ} (hv : v ∈ insert (bfp_A d n) (bfp_D d n)) :
    d v + n < bfp_B d n := by
  have hle := Finset.le_sup (f := fun v => d v + n) (s :=
    insert (bfp_a n (bfp_state d n))
      ((bfp_state d n).1 ∪ (bfp_state d n).2)) (by
    simpa [bfp_A, bfp_D, bfp_Dom, bfp_Ran] using hv)
  unfold bfp_B bfp_b
  omega

theorem bfp_B_not_mem (hd : ∀ j, j < d j) (n : ℕ) :
    bfp_B d n ∉ insert (bfp_A d n) (bfp_D d n) := by
  intro hmem
  have h1 := bfp_B_gt hmem
  have h2 := hd (bfp_B d n)
  omega

theorem bfp_B_not_mem_D (hd : ∀ j, j < d j) (n : ℕ) : bfp_B d n ∉ bfp_D d n :=
  fun h => bfp_B_not_mem hd n (Finset.mem_insert_of_mem h)

theorem bfp_B_ne_A (hd : ∀ j, j < d j) (n : ℕ) : bfp_B d n ≠ bfp_A d n :=
  fun h => bfp_B_not_mem hd n (by rw [h]; exact Finset.mem_insert_self _ _)

/-- x_n 是新定义域点，y_n 是新值域点。 -/
theorem bfp_X_not_mem_Dom (hd : ∀ j, j < d j) (n : ℕ) : bfp_X d n ∉ bfp_Dom d n := by
  by_cases hn : Even n
  · have : bfp_X d n = bfp_leastMissing (bfp_Dom d n) := by
      simp [bfp_X, bfp_x, bfp_a, hn, bfp_Dom]
    rw [this]
    exact bfp_leastMissing_not_mem _
  · have : bfp_X d n = bfp_B d n := by simp [bfp_X, bfp_x, bfp_B, hn]
    rw [this]
    exact fun h => bfp_B_not_mem_D hd n (Finset.mem_union_left _ h)

theorem bfp_Y_not_mem_Ran (hd : ∀ j, j < d j) (n : ℕ) : bfp_Y d n ∉ bfp_Ran d n := by
  by_cases hn : Even n
  · have : bfp_Y d n = bfp_B d n := by simp [bfp_Y, bfp_y, bfp_B, hn]
    rw [this]
    exact fun h => bfp_B_not_mem_D hd n (Finset.mem_union_right _ h)
  · have : bfp_Y d n = bfp_leastMissing (bfp_Ran d n) := by
      simp [bfp_Y, bfp_y, bfp_a, hn, bfp_Ran]
    rw [this]
    exact bfp_leastMissing_not_mem _

theorem bfp_X_mem_Dom {i n : ℕ} (h : i < n) : bfp_X d i ∈ bfp_Dom d n :=
  bfp_Dom_mono (Nat.succ_le_of_lt h) (by
    rw [bfp_Dom_succ]; exact Finset.mem_insert_self _ _)

theorem bfp_Y_mem_Ran {i n : ℕ} (h : i < n) : bfp_Y d i ∈ bfp_Ran d n :=
  bfp_Ran_mono (Nat.succ_le_of_lt h) (by
    rw [bfp_Ran_succ]; exact Finset.mem_insert_self _ _)

/-- 早于 n 的边两端点都在 D_n 中。 -/
theorem bfp_endpoints_mem_D {i n : ℕ} (h : i < n) :
    bfp_X d i ∈ bfp_D d n ∧ bfp_Y d i ∈ bfp_D d n :=
  ⟨Finset.mem_union_left _ (bfp_X_mem_Dom h),
   Finset.mem_union_right _ (bfp_Y_mem_Ran h)⟩

theorem bfp_X_injective (hd : ∀ j, j < d j) : Function.Injective (bfp_X d) := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (hij ▸ bfp_X_mem_Dom h) (bfp_X_not_mem_Dom hd j)
  · exact h
  · exact absurd (hij ▸ bfp_X_mem_Dom h) (bfp_X_not_mem_Dom hd i)

theorem bfp_Y_injective (hd : ∀ j, j < d j) : Function.Injective (bfp_Y d) := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (hij ▸ bfp_Y_mem_Ran h) (bfp_Y_not_mem_Ran hd j)
  · exact h
  · exact absurd (hij ▸ bfp_Y_mem_Ran h) (bfp_Y_not_mem_Ran hd i)

/-- b_n 两两不同：b_i ∈ D_{i+1} ⊆ D_j（i<j），而 b_j ∉ D_j。 -/
theorem bfp_B_injective (hd : ∀ j, j < d j) : Function.Injective (bfp_B d) := by
  have hmem : ∀ i, bfp_B d i ∈ bfp_D d (i + 1) := by
    intro i
    by_cases hn : Even i
    · have : bfp_B d i = bfp_Y d i := by simp [bfp_B, bfp_Y, bfp_y, hn]
      rw [this]
      exact Finset.mem_union_right _ (by
        rw [bfp_Ran_succ]; exact Finset.mem_insert_self _ _)
    · have : bfp_B d i = bfp_X d i := by simp [bfp_B, bfp_X, bfp_x, hn]
      rw [this]
      exact Finset.mem_union_left _ (by
        rw [bfp_Dom_succ]; exact Finset.mem_insert_self _ _)
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (hij ▸ bfp_D_mono (Nat.succ_le_of_lt h) (hmem i))
      (bfp_B_not_mem_D hd j)
  · exact h
  · exact absurd (hij ▸ bfp_D_mono (Nat.succ_le_of_lt h) (hmem j))
      (bfp_B_not_mem_D hd i)

/-- 关键局部性质 (*)：g ∈ K_n ⇒ g(b_n) ∉ D_n ∪ {a_n}。 -/
theorem bfp_star {n : ℕ} {g : Equiv.Perm ℕ} (hg : g ∈ bfp_K d n) :
    g (bfp_B d n) ∉ insert (bfp_A d n) (bfp_D d n) := by
  intro hmem
  have h1 := bfp_B_gt hmem
  have h2 := bfp_inv_mem_K hg (g (bfp_B d n))
  have h3 : g⁻¹ (g (bfp_B d n)) ≤ d (g (bfp_B d n)) + n :=
    le_trans (le_max_left _ _) h2
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel] at h3
  simp only [Equiv.Perm.coe_one, id_eq] at h3
  omega

/-- 定义域穷竭：偶步加入最小缺失定义域点。 -/
theorem bfp_dom_exhaust (hd : ∀ j, j < d j) (u : ℕ) : ∃ n, bfp_X d n = u := by
  by_contra hcon
  push_neg at hcon
  have hnotmem : ∀ n, u ∉ bfp_Dom d n := by
    intro n
    induction n with
    | zero => simp [bfp_Dom, bfp_state]
    | succ n ih =>
      rw [bfp_Dom_succ]
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hcon n h.symm, ih⟩
  -- 偶步 x_{2t} = 最小缺失定义域点 ≤ u，与单射矛盾
  have hle : ∀ t, bfp_X d (2 * t) ≤ u := by
    intro t
    by_contra hgt
    push_neg at hgt
    have hev : Even (2 * t) := ⟨t, by ring⟩
    have hx : bfp_X d (2 * t) = bfp_leastMissing (bfp_Dom d (2 * t)) := by
      simp [bfp_X, bfp_x, bfp_a, hev, bfp_Dom]
    rw [hx] at hgt
    exact hnotmem _ (bfp_mem_of_lt_leastMissing hgt)
  have hcard : (Finset.range (u + 2)).card
      ≤ (Finset.range (u + 1)).card := by
    have himg : (Finset.range (u + 2)).image (fun t => bfp_X d (2 * t))
        ⊆ Finset.range (u + 1) := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
      obtain ⟨t, _, rfl⟩ := hx
      exact Nat.lt_succ_of_le (hle t)
    calc (Finset.range (u + 2)).card
        = ((Finset.range (u + 2)).image (fun t => bfp_X d (2 * t))).card := by
          rw [Finset.card_image_of_injective]
          intro s t hst
          have := bfp_X_injective hd hst
          omega
      _ ≤ (Finset.range (u + 1)).card := Finset.card_le_card himg
  simp at hcard

/-- 值域穷竭：奇步加入最小缺失值域点。 -/
theorem bfp_ran_exhaust (hd : ∀ j, j < d j) (u : ℕ) : ∃ n, bfp_Y d n = u := by
  by_contra hcon
  push_neg at hcon
  have hnotmem : ∀ n, u ∉ bfp_Ran d n := by
    intro n
    induction n with
    | zero => simp [bfp_Ran, bfp_state]
    | succ n ih =>
      rw [bfp_Ran_succ]
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hcon n h.symm, ih⟩
  have hle : ∀ t, bfp_Y d (2 * t + 1) ≤ u := by
    intro t
    by_contra hgt
    push_neg at hgt
    have hodd : ¬ Even (2 * t + 1) := by
      simp [Nat.even_add_one, Nat.even_mul]
    have hy : bfp_Y d (2 * t + 1) = bfp_leastMissing (bfp_Ran d (2 * t + 1)) := by
      simp [bfp_Y, bfp_y, bfp_a, hodd, bfp_Ran]
    rw [hy] at hgt
    exact hnotmem _ (bfp_mem_of_lt_leastMissing hgt)
  have hcard : (Finset.range (u + 2)).card
      ≤ (Finset.range (u + 1)).card := by
    have himg : (Finset.range (u + 2)).image (fun t => bfp_Y d (2 * t + 1))
        ⊆ Finset.range (u + 1) := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
      obtain ⟨t, _, rfl⟩ := hx
      exact Nat.lt_succ_of_le (hle t)
    calc (Finset.range (u + 2)).card
        = ((Finset.range (u + 2)).image (fun t => bfp_Y d (2 * t + 1))).card := by
          rw [Finset.card_image_of_injective]
          intro s t hst
          have := bfp_Y_injective hd hst
          omega
      _ ≤ (Finset.range (u + 1)).card := Finset.card_le_card himg
  simp at hcard

/-- 构造的置换 h = ⋃ p_n（选择公理取边指标，非实例构造）。 -/
noncomputable def bfp_h (hd : ∀ j, j < d j) : Equiv.Perm ℕ where
  toFun u := bfp_Y d (Classical.choose (bfp_dom_exhaust hd u))
  invFun v := bfp_X d (Classical.choose (bfp_ran_exhaust hd v))
  left_inv u := by
    have h1 := Classical.choose_spec (bfp_dom_exhaust hd u)
    have h2 := Classical.choose_spec
      (bfp_ran_exhaust hd (bfp_Y d (Classical.choose (bfp_dom_exhaust hd u))))
    have h3 : Classical.choose
        (bfp_ran_exhaust hd (bfp_Y d (Classical.choose (bfp_dom_exhaust hd u))))
        = Classical.choose (bfp_dom_exhaust hd u) :=
      bfp_Y_injective hd h2
    simp only [h3]
    exact h1
  right_inv v := by
    have h1 := Classical.choose_spec (bfp_ran_exhaust hd v)
    have h2 := Classical.choose_spec
      (bfp_dom_exhaust hd (bfp_X d (Classical.choose (bfp_ran_exhaust hd v))))
    have h3 : Classical.choose
        (bfp_dom_exhaust hd (bfp_X d (Classical.choose (bfp_ran_exhaust hd v))))
        = Classical.choose (bfp_ran_exhaust hd v) :=
      bfp_X_injective hd h2
    simp only [h3]
    exact h1

theorem bfp_h_X (hd : ∀ j, j < d j) (n : ℕ) : bfp_h hd (bfp_X d n) = bfp_Y d n := by
  have h2 := Classical.choose_spec (bfp_dom_exhaust hd (bfp_X d n))
  have h3 : Classical.choose (bfp_dom_exhaust hd (bfp_X d n)) = n :=
    bfp_X_injective hd h2
  simp [bfp_h, h3]

theorem bfp_h_inv_Y (hd : ∀ j, j < d j) (n : ℕ) : ((bfp_h hd)⁻¹ : Equiv.Perm ℕ) (bfp_Y d n) = bfp_X d n := by
  have h := congrArg ((bfp_h hd)⁻¹ : Equiv.Perm ℕ) (bfp_h_X hd n)
  simpa using h.symm

/-- 每点是唯一一条边的定义域端点 / 值域端点。 -/
theorem bfp_exists_edge (hd : ∀ j, j < d j) (u : ℕ) :
    ∃ n, u = bfp_X d n ∧ bfp_h hd u = bfp_Y d n := by
  obtain ⟨n, hn⟩ := bfp_dom_exhaust hd u
  exact ⟨n, hn.symm, by rw [← hn]; exact bfp_h_X hd n⟩

theorem bfp_exists_edge_inv (hd : ∀ j, j < d j) (u : ℕ) :
    ∃ n, u = bfp_Y d n ∧ ((bfp_h hd)⁻¹ : Equiv.Perm ℕ) u = bfp_X d n := by
  obtain ⟨n, hn⟩ := bfp_ran_exhaust hd u
  exact ⟨n, hn.symm, by rw [← hn]; exact bfp_h_inv_Y hd n⟩

/-- 边 n 的两端点即 {a_n, b_n}。 -/
theorem bfp_endpoints (n : ℕ) :
    (bfp_X d n = bfp_A d n ∧ bfp_Y d n = bfp_B d n) ∨
    (bfp_X d n = bfp_B d n ∧ bfp_Y d n = bfp_A d n) := by
  by_cases hn : Even n
  · left
    constructor <;> simp [bfp_X, bfp_Y, bfp_x, bfp_y, bfp_A, bfp_B, hn]
  · right
    constructor <;> simp [bfp_X, bfp_Y, bfp_x, bfp_y, bfp_A, bfp_B, hn]

end Construction

/-! ## §2 词、既约形与闭路径论证 -/

/-- 字母：G 元或 h^±1（true 为 h，false 为 h⁻¹）。 -/
@[reducible]
def bfp_Ltr (G : Subgroup (Equiv.Perm ℕ)) := G ⊕ Bool

variable {G : Subgroup (Equiv.Perm ℕ)}

/-- 字母的置换值。 -/
def bfp_apply (h : Equiv.Perm ℕ) : bfp_Ltr G → Equiv.Perm ℕ
  | Sum.inl g => (g : Equiv.Perm ℕ)
  | Sum.inr true => h
  | Sum.inr false => h⁻¹

/-- 词值：按应用顺序 [l₀,…,l_{m-1}] 依次作用。 -/
def bfp_eval (h : Equiv.Perm ℕ) : List (bfp_Ltr G) → Equiv.Perm ℕ
  | [] => 1
  | l :: w => bfp_eval h w * bfp_apply h l

theorem bfp_eval_append (h : Equiv.Perm ℕ) (w₁ w₂ : List (bfp_Ltr G)) :
    bfp_eval h (w₁ ++ w₂) = bfp_eval h w₂ * bfp_eval h w₁ := by
  induction w₁ with
  | nil => simp [bfp_eval]
  | cons l w₁ ih =>
    simp only [List.cons_append, bfp_eval, ih, mul_assoc]

theorem bfp_eval_singleton (h : Equiv.Perm ℕ) (l : bfp_Ltr G) :
    bfp_eval h [l] = bfp_apply h l := by
  simp [bfp_eval]

/-- 字母求逆。 -/
def bfp_linv : bfp_Ltr G → bfp_Ltr G
  | Sum.inl g => Sum.inl g⁻¹
  | Sum.inr ε => Sum.inr (!ε)

theorem bfp_apply_linv (h : Equiv.Perm ℕ) (l : bfp_Ltr G) :
    bfp_apply h (bfp_linv l) = (bfp_apply h l)⁻¹ := by
  cases l with
  | inl g => simp [bfp_linv, bfp_apply]
  | inr ε => cases ε <;> simp [bfp_linv, bfp_apply]

theorem bfp_eval_reverse_map_linv (h : Equiv.Perm ℕ) (w : List (bfp_Ltr G)) :
    bfp_eval h (w.reverse.map bfp_linv) = (bfp_eval h w)⁻¹ := by
  induction w with
  | nil => simp [bfp_eval]
  | cons l w ih =>
    have hrev : (l :: w).reverse.map bfp_linv
        = w.reverse.map bfp_linv ++ [bfp_linv l] := by simp
    rw [hrev, bfp_eval_append, bfp_eval_singleton, bfp_apply_linv, ih]
    simp [bfp_eval, mul_inv_rev]

/-- 循环既约：G 字母非平凡、无相邻 G-G、无相邻互逆 h 字母，
且首尾亦然。 -/
def bfp_Reduced (w : List (bfp_Ltr G)) : Prop :=
  (∀ pre a post, w = pre ++ [Sum.inl a] ++ post → a ≠ 1) ∧
  (∀ pre a b post, w = pre ++ [Sum.inl a, Sum.inl b] ++ post → False) ∧
  (∀ pre ε post, w = pre ++ [Sum.inr ε, Sum.inr (!ε)] ++ post → False) ∧
  (∀ mid a b, w = [Sum.inl a] ++ mid ++ [Sum.inl b] → False) ∧
  (∀ mid ε, w = [Sum.inr ε] ++ mid ++ [Sum.inr (!ε)] → False)

/-- 路径：从 u 出发依次作用字母序列 ℓ。 -/
def bfp_path (h : Equiv.Perm ℕ) (ℓ : ℕ → bfp_Ltr G) (u : ℕ) : ℕ → ℕ
  | 0 => u
  | t + 1 => bfp_apply h (ℓ t) (bfp_path h ℓ u t)

theorem bfp_path_succ (h : Equiv.Perm ℕ) (ℓ : ℕ → bfp_Ltr G) (u t : ℕ) :
    bfp_path h ℓ u (t + 1) = bfp_apply h (ℓ t) (bfp_path h ℓ u t) := rfl

/-- 有限集上单调性质的统一界。 -/
theorem bfp_exists_forall_finset {α : Type*} [DecidableEq α] (s : Finset α)
    {P : α → ℕ → Prop} (hmono : ∀ a, Monotone (P a))
    (h : ∀ a ∈ s, ∃ n, P a n) : ∃ N, ∀ a ∈ s, P a N := by
  induction s using Finset.induction with
  | empty => exact ⟨0, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert a s has ih =>
    obtain ⟨N₁, hN₁⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    obtain ⟨N₂, hN₂⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨max N₁ N₂, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hmono x (le_max_right _ _) hN₂
    · exact hmono x (le_max_left _ _) (hN₁ x hx)


/-- 边两端点不同。 -/
theorem bfp_X_ne_Y {d : ℕ → ℕ} (hd : ∀ j, j < d j) (n : ℕ) :
    bfp_X d n ≠ bfp_Y d n := by
  rcases bfp_endpoints n with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact fun h => bfp_B_ne_A hd n h.symm
  · exact bfp_B_ne_A hd n

/-- 两条边不能互为反向同一对端点（边对唯一）。 -/
theorem bfp_not_swap {d : ℕ → ℕ} (hd : ∀ j, j < d j) {n n' : ℕ} :
    ¬ (bfp_X d n = bfp_Y d n' ∧ bfp_Y d n = bfp_X d n') := by
  rintro ⟨h1, h2⟩
  rcases lt_trichotomy n n' with h | h | h
  · -- X n, Y n ∈ D n'，而 {X n', Y n'} = {A n', B n'}，B n' ∉ D n'
    have hmem := bfp_endpoints_mem_D (d := d) h
    have hXn' : bfp_X d n' ∈ bfp_D d n' := h2 ▸ hmem.2
    have hYn' : bfp_Y d n' ∈ bfp_D d n' := h1 ▸ hmem.1
    rcases bfp_endpoints n' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact bfp_B_not_mem_D hd n' (e2 ▸ hYn')
    · exact bfp_B_not_mem_D hd n' (e1 ▸ hXn')
  · subst h
    exact bfp_X_ne_Y hd n h1
  · have hXn : bfp_X d n ∈ bfp_D d n := h1 ▸ (bfp_endpoints_mem_D (d := d) h).2
    have hYn : bfp_Y d n ∈ bfp_D d n := h2 ▸ (bfp_endpoints_mem_D (d := d) h).1
    rcases bfp_endpoints n with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact bfp_B_not_mem_D hd n (e2 ▸ hYn)
    · exact bfp_B_not_mem_D hd n (e1 ▸ hXn)

/-- 列表单点分解。 -/
theorem bfp_decomp_single {α : Type*} (w : List α) {r : ℕ}
    (hr : r < w.length) :
    w = w.take r ++ [w.get ⟨r, hr⟩] ++ w.drop (r + 1) := by
  induction w generalizing r with
  | nil => simp at hr
  | cons a w ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hr' : r < w.length := by simpa using hr
      have hih := ih hr'
      show a :: w = a :: (w.take r ++ [w.get ⟨r, hr'⟩] ++ w.drop (r + 1))
      exact congrArg (a :: ·) hih

/-- 列表相邻两点分解。 -/
theorem bfp_decomp_pair {α : Type*} (w : List α) {r : ℕ}
    (hr : r + 1 < w.length) :
    w = w.take r ++ [w.get ⟨r, by omega⟩, w.get ⟨r + 1, hr⟩]
      ++ w.drop (r + 2) := by
  induction w generalizing r with
  | nil => simp at hr
  | cons a w ih =>
    cases r with
    | zero =>
      cases w with
      | nil => simp at hr
      | cons b w => simp
    | succ r =>
      have hr' : r + 1 < w.length := by simpa using hr
      have hih := ih hr'
      show a :: w = a :: (w.take r
        ++ [w.get ⟨r, by omega⟩, w.get ⟨r + 1, hr'⟩] ++ w.drop (r + 2))
      exact congrArg (a :: ·) hih



/-- 周期字母序列 ℓ i = w[i mod m]。 -/
def bfp_letters (w : List (bfp_Ltr G)) (hw : 0 < w.length) (i : ℕ) :
    bfp_Ltr G :=
  w.get ⟨i % w.length, Nat.mod_lt _ hw⟩

theorem bfp_letters_mem (w : List (bfp_Ltr G)) (hw : 0 < w.length) (i : ℕ) :
    bfp_letters w hw i ∈ w :=
  List.get_mem _ _

theorem bfp_letters_period (w : List (bfp_Ltr G)) (hw : 0 < w.length)
    (i : ℕ) : bfp_letters w hw (i + w.length) = bfp_letters w hw i := by
  unfold bfp_letters
  congr 1
  exact Fin.ext (Nat.add_mod_right i _)

theorem bfp_letters_add_mul (w : List (bfp_Ltr G)) (hw : 0 < w.length)
    (i k : ℕ) : bfp_letters w hw (i + k * w.length) = bfp_letters w hw i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : i + (k + 1) * w.length = (i + k * w.length) + w.length := by ring
    rw [this, bfp_letters_period, ih]

theorem bfp_letters_of_lt (w : List (bfp_Ltr G)) (hw : 0 < w.length)
    {i : ℕ} (hi : i < w.length) :
    bfp_letters w hw i = w.get ⟨i, hi⟩ := by
  unfold bfp_letters
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hi)

theorem bfp_succ_mod (i m : ℕ) : (i + 1) % m = (i % m + 1) % m := by
  conv_lhs => rw [show i + 1 = (i % m + 1) + m * (i / m) by
    have := Nat.div_add_mod i m; omega]
  rw [Nat.add_mul_mod_self_left]

/-- 路径走满一词 = 词值作用。 -/
theorem bfp_path_length (h : Equiv.Perm ℕ) (w : List (bfp_Ltr G))
    (hw : 0 < w.length) (u : ℕ) :
    bfp_path h (bfp_letters w hw) u w.length = bfp_eval h w u := by
  have key : ∀ t (ht : t ≤ w.length),
      bfp_path h (bfp_letters w hw) u t = bfp_eval h (w.take t) u := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have ht' : t < w.length := ht
      have htake : w.take (t + 1) = w.take t ++ [w.get ⟨t, ht'⟩] := by
        have hdec := bfp_decomp_single w ht'
        conv_lhs => rw [hdec]
        simp [List.take_append, List.length_take, ht'.le]
      rw [bfp_path_succ, ih ht'.le, htake, bfp_eval_append,
        bfp_eval_singleton, bfp_letters_of_lt w hw ht']
      rfl
  rw [key w.length le_rfl, List.take_of_length_le le_rfl]

/-- 路径平移。 -/
theorem bfp_path_add (h : Equiv.Perm ℕ) (ℓ : ℕ → bfp_Ltr G) (u s t : ℕ) :
    bfp_path h ℓ u (s + t)
      = bfp_path h (fun i => ℓ (s + i)) (bfp_path h ℓ u s) t := by
  induction t with
  | zero => simp [bfp_path]
  | succ t ih =>
    have : s + (t + 1) = (s + t) + 1 := by ring
    rw [this, bfp_path_succ, ih, bfp_path_succ]

/-- 在第一个 h 字母处切分词。 -/
theorem bfp_split_first_h {w : List (bfp_Ltr G)}
    (h : ∃ ε, Sum.inr ε ∈ w) :
    ∃ pre ε post, w = pre ++ Sum.inr ε :: post
      ∧ ∀ l ∈ pre, ∃ a, l = Sum.inl a := by
  induction w with
  | nil => obtain ⟨ε, hε⟩ := h; exact ((List.mem_nil_iff _).mp hε).elim
  | cons l w ih =>
    cases l with
    | inr ε => exact ⟨[], ε, w, rfl, fun l hl => ((List.mem_nil_iff l).mp hl).elim⟩
    | inl a =>
      obtain ⟨ε, hε⟩ := h
      have hεw : Sum.inr ε ∈ w := by
        rcases List.mem_cons.mp hε with h1 | h1
        · simp at h1
        · exact h1
      obtain ⟨pre, ε', post, hw, hpre⟩ := ih ⟨ε, hεw⟩
      refine ⟨Sum.inl a :: pre, ε', post, by rw [hw]; rfl, fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨a, rfl⟩
      · exact hpre l hl



/-- 既约词的循环相邻性：相邻字母不能同为 G、不能互逆，G 字母非平凡。 -/
theorem bfp_adjacent {w : List (bfp_Ltr G)} (hw : 0 < w.length)
    (hred : bfp_Reduced w) (hcontains : ∃ ε, Sum.inr ε ∈ w) :
    (∀ i a b, bfp_letters w hw i = Sum.inl a
      → bfp_letters w hw (i + 1) = Sum.inl b → False) ∧
    (∀ i ε, bfp_letters w hw i = Sum.inr ε
      → bfp_letters w hw (i + 1) = Sum.inr (!ε) → False) ∧
    (∀ i a, bfp_letters w hw i = Sum.inl a → a ≠ 1) := by
  -- 相邻对分解：线性相邻 / 首尾相邻 / 长度 1
  have hdecomp : ∀ i,
      (∃ pre post, w = pre ++ [bfp_letters w hw i, bfp_letters w hw (i + 1)]
        ++ post) ∨
      (∃ mid, w = [bfp_letters w hw (i + 1)] ++ mid
        ++ [bfp_letters w hw i]) ∨
      w.length = 1 := by
    intro i
    by_cases hr : i % w.length + 1 < w.length
    · left
      have e2 : bfp_letters w hw (i + 1)
          = w.get ⟨i % w.length + 1, hr⟩ := by
        unfold bfp_letters
        exact congrArg w.get (Fin.ext (by show (i + 1) % w.length = i % w.length + 1; rw [bfp_succ_mod, Nat.mod_eq_of_lt hr]))
      exact ⟨w.take (i % w.length), w.drop (i % w.length + 2),
        (bfp_decomp_pair w hr).trans (by rw [← e2]; rfl)⟩
    · by_cases hm1 : w.length = 1
      · exact Or.inr (Or.inr hm1)
      · right; left
        have hlen2 : 2 ≤ w.length := by omega
        have hrlt : i % w.length < w.length := Nat.mod_lt _ hw
        have hreq : i % w.length = w.length - 1 := by omega
        have e_last : bfp_letters w hw i
            = w.get ⟨w.length - 1, by omega⟩ := by
          unfold bfp_letters
          exact congrArg w.get (Fin.ext hreq)
        have e_first : bfp_letters w hw (i + 1)
            = w.get ⟨0, hw⟩ := by
          unfold bfp_letters
          apply congrArg w.get
          apply Fin.ext
          show (i + 1) % w.length = 0
          rw [bfp_succ_mod, hreq]
          have : w.length - 1 + 1 = w.length := by omega
          rw [this, Nat.mod_self]
        have htake : w.take (w.length - 1) ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          simp [List.length_take, Nat.min_eq_left (by omega : w.length - 1 ≤ w.length)] at hlen
          omega
        obtain ⟨f, mid, hmid⟩ := List.exists_cons_of_ne_nil htake
        have hw2 : w = (f :: mid) ++ [w.get ⟨w.length - 1, by omega⟩] := by
          have hdec := bfp_decomp_single w (r := w.length - 1) (by omega)
          have hdrop : w.drop (w.length - 1 + 1) = [] := by
            have : w.length - 1 + 1 = w.length := by omega
            rw [this, List.drop_length]
          rw [hdrop, List.append_nil, hmid] at hdec
          exact hdec
        have hw1 : w = [w.get ⟨0, hw⟩] ++ w.drop 1 := by
          have hdec := bfp_decomp_single w (r := 0) hw
          simpa using hdec
        have hf : f = w.get ⟨0, hw⟩ := by
          have h := hw1.symm.trans hw2
          simp only [List.cons_append, List.nil_append] at h
          exact (List.cons.inj h).1.symm
        exact ⟨mid, hw2.trans (by simp only [hf, ← e_first, ← e_last, List.cons_append, List.nil_append])⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i a b hi hi1
    rcases hdecomp i with ⟨pre, post, hw'⟩ | ⟨mid, hw'⟩ | hm1
    · rw [hi, hi1] at hw'
      exact hred.2.1 pre a b post hw'
    · rw [hi, hi1] at hw'
      exact hred.2.2.2.1 mid b a hw'
    · obtain ⟨ε, hε⟩ := hcontains
      obtain ⟨x, hx⟩ : ∃ x, w = [x] := by
        cases w with
        | nil => simp at hm1
        | cons x w =>
          cases w with
          | nil => exact ⟨x, rfl⟩
          | cons y w => simp only [List.length_cons] at hm1; omega
      have h1 : Sum.inl a ∈ w := hi ▸ bfp_letters_mem w hw i
      rw [hx] at h1 hε
      simp only [List.mem_singleton] at h1 hε
      rw [← h1] at hε
      simp at hε
  · intro i ε hi hi1
    rcases hdecomp i with ⟨pre, post, hw'⟩ | ⟨mid, hw'⟩ | hm1
    · rw [hi, hi1] at hw'
      exact hred.2.2.1 pre ε post hw'
    · rw [hi, hi1] at hw'
      exact hred.2.2.2.2 mid (!ε) (by simpa using hw')
    · have hsame : bfp_letters w hw i = bfp_letters w hw (i + 1) := by
        unfold bfp_letters
        apply congrArg w.get
        apply Fin.ext
        simp [hm1]
      rw [hi, hi1] at hsame
      have : ε = !ε := Sum.inr.inj hsame
      cases ε <;> simp at this
  · intro i a hi
    have hdec := bfp_decomp_single w (r := i % w.length) (Nat.mod_lt _ hw)
    rw [show w.get ⟨i % w.length, Nat.mod_lt _ hw⟩ = Sum.inl a from hi] at hdec
    exact hred.1 _ a _ hdec


/-- 路径走 t 步 = 前缀词值作用。 -/
theorem bfp_path_take (h : Equiv.Perm ℕ) (w : List (bfp_Ltr G))
    (hw : 0 < w.length) (u : ℕ) {t : ℕ} (ht : t ≤ w.length) :
    bfp_path h (bfp_letters w hw) u t = bfp_eval h (w.take t) u := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht' : t < w.length := ht
    have htake : w.take (t + 1) = w.take t ++ [w.get ⟨t, ht'⟩] := by
      have hdec := bfp_decomp_single w ht'
      conv_lhs => rw [hdec]
      simp [List.take_append, List.length_take, ht'.le]
    rw [bfp_path_succ, ih ht'.le, htake, bfp_eval_append,
      bfp_eval_singleton, bfp_letters_of_lt w hw ht']
    rfl

/-- 词在第一个 h 字母处的字母值。 -/
theorem bfp_letters_append (pre post : List (bfp_Ltr G)) (ε : Bool)
    (h : 0 < (pre ++ Sum.inr ε :: post).length) :
    bfp_letters (pre ++ Sum.inr ε :: post) h pre.length = Sum.inr ε := by
  unfold bfp_letters
  have hidx : (⟨pre.length % (pre ++ Sum.inr ε :: post).length,
        Nat.mod_lt _ h⟩ : Fin (pre ++ Sum.inr ε :: post).length)
      = ⟨pre.length, by simp [List.length_append]⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by simp [List.length_append]))
  rw [hidx]
  simp

/-- §2 关键引理：含 h 字母的循环既约词周期点有限（闭路径最大边论证）。 -/
theorem bfp_key {d : ℕ → ℕ} (hd : ∀ j, j < d j)
    (hGfp : bfp_Fp G) (hGcov : ∀ g ∈ G, ∃ n, g ∈ bfp_K d n)
    {w : List (bfp_Ltr G)} (hred : bfp_Reduced w)
    (hcontains : ∃ ε, Sum.inr ε ∈ w) :
    (bfp_Per (bfp_eval (bfp_h hd) w)).Finite := by
  classical
  obtain ⟨pre, ε₀, post, hw_eq, hpre⟩ := bfp_split_first_h hcontains
  have hw : 0 < w.length := by
    rw [hw_eq]; simp [List.length_append]
  obtain ⟨hnoGG, hnoInv, hGne⟩ := bfp_adjacent hw hred hcontains
  -- 统一界 N：G 字母（及逆）落在 K_N 内，且 b_t（t≥N）不是其不动点
  obtain ⟨N₁, hN₁⟩ := bfp_exists_forall_finset w.toFinset
    (P := fun l n => ∀ a, l = Sum.inl a
      → (a : Equiv.Perm ℕ) ∈ bfp_K d n ∧ ((a : Equiv.Perm ℕ))⁻¹ ∈ bfp_K d n)
    (fun l n₁ n₂ hle hP a ha =>
      ⟨bfp_K_mono d hle (hP a ha).1, bfp_K_mono d hle (hP a ha).2⟩)
    (by
      intro l hl
      cases l with
      | inr ε => exact ⟨0, fun a ha => by simp at ha⟩
      | inl a =>
        obtain ⟨n, hn⟩ := hGcov (a : Equiv.Perm ℕ) a.2
        exact ⟨n, fun a' ha' => by
          have h : a = a' := Sum.inl.inj ha'
          subst h
          exact ⟨hn, bfp_inv_mem_K hn⟩⟩)
  obtain ⟨N₂, hN₂⟩ := bfp_exists_forall_finset w.toFinset
    (P := fun l n => ∀ a, l = Sum.inl a → ∀ t, n ≤ t
      → (a : Equiv.Perm ℕ) (bfp_B d t) ≠ bfp_B d t
        ∧ ((a : Equiv.Perm ℕ))⁻¹ (bfp_B d t) ≠ bfp_B d t)
    (fun l n₁ n₂ hle hP a ha t ht => hP a ha t (le_trans hle ht))
    (by
      intro l hl
      cases l with
      | inr ε => exact ⟨0, fun a ha => by simp at ha⟩
      | inl a =>
        have hlw : Sum.inl a ∈ w := List.mem_toFinset.mp hl
        have ha1 : a ≠ 1 := by
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp hlw
          exact hGne i.1 a (by rw [bfp_letters_of_lt w hw i.2]; exact hi)
        have hfix : {u | (a : Equiv.Perm ℕ) u = u}.Finite :=
          bfp_finite_fixed (hGfp (a : Equiv.Perm ℕ) a.2
            (fun h => ha1 (Subtype.ext (by simpa using h))))
        have hfix' : {u | ((a : Equiv.Perm ℕ))⁻¹ u = u}.Finite :=
          bfp_finite_fixed (hGfp ((a : Equiv.Perm ℕ))⁻¹ (G.inv_mem a.2)
            (fun h => ha1 (Subtype.ext (by simpa using inv_eq_one.mp h))))
        have hS : {t | bfp_B d t ∈ {u | (a : Equiv.Perm ℕ) u = u}
            ∪ {u | ((a : Equiv.Perm ℕ))⁻¹ u = u}}.Finite :=
          (hfix.union hfix').preimage (bfp_B_injective hd).injOn
        obtain ⟨N₂, hN₂⟩ := hS.bddAbove
        refine ⟨N₂ + 1, fun a' ha' t ht => ?_⟩
        have h : a = a' := Sum.inl.inj ha'
        subst h
        constructor <;> intro hEq
        · exact absurd (hN₂ (show t ∈ {t | bfp_B d t
              ∈ {u | (a : Equiv.Perm ℕ) u = u}
              ∪ {u | ((a : Equiv.Perm ℕ))⁻¹ u = u}} from Or.inl hEq))
            (by omega)
        · exact absurd (hN₂ (show t ∈ {t | bfp_B d t
              ∈ {u | (a : Equiv.Perm ℕ) u = u}
              ∪ {u | ((a : Equiv.Perm ℕ))⁻¹ u = u}} from Or.inr hEq))
            (by omega))
  set N := max N₁ N₂ with hNdef
  have hN₁' : ∀ l ∈ w, ∀ a, l = Sum.inl a
      → (a : Equiv.Perm ℕ) ∈ bfp_K d N
        ∧ ((a : Equiv.Perm ℕ))⁻¹ ∈ bfp_K d N := by
    intro l hl a ha
    have h := hN₁ l (List.mem_toFinset.mpr hl) a ha
    exact ⟨bfp_K_mono d (le_max_left _ _) h.1,
      bfp_K_mono d (le_max_left _ _) h.2⟩
  have hN₂' : ∀ l ∈ w, ∀ a, l = Sum.inl a → ∀ t, N ≤ t
      → (a : Equiv.Perm ℕ) (bfp_B d t) ≠ bfp_B d t
        ∧ ((a : Equiv.Perm ℕ))⁻¹ (bfp_B d t) ≠ bfp_B d t := by
    intro l hl a ha t ht
    exact hN₂ l (List.mem_toFinset.mpr hl) a ha t
      (le_trans (le_max_right _ _) ht)
  have hpre_lt : pre.length < w.length := by
    rw [hw_eq]; simp [List.length_append]
  have hℓpre : bfp_letters w hw pre.length = Sum.inr ε₀ := by
    subst hw_eq
    exact bfp_letters_append pre post ε₀ _
  -- 周期点集含于有限集的原像
  refine Set.Finite.subset
    (s := ((bfp_eval (bfp_h hd) pre)⁻¹ : Equiv.Perm ℕ)
      '' ⋃ i ∈ Finset.range N, ({bfp_X d i, bfp_Y d i} : Set ℕ)) ?_ ?_
  · exact Set.Finite.image _
      ((Finset.finite_toSet _).biUnion (fun i _ => Set.Finite.insert _ (Set.finite_singleton _)))
  · intro u hu
    obtain ⟨k, hk1, hk⟩ := hu
    set ℓ := bfp_letters w hw with hℓdef
    set V := bfp_path (bfp_h hd) ℓ u with hVdef
    have hVstep : ∀ t, V (t + 1) = bfp_apply (bfp_h hd) (ℓ t) (V t) :=
      fun t => rfl
    have hVmul : ∀ k, V (k * w.length)
        = ((bfp_eval (bfp_h hd) w) ^ k) u := by
      intro k
      induction k with
      | zero => simp [hVdef, bfp_path]
      | succ k ih =>
        have h1 : V ((k + 1) * w.length)
            = bfp_eval (bfp_h hd) w (V (k * w.length)) := by
          have hshift : (k + 1) * w.length = k * w.length + w.length := by ring
          rw [hshift]
          show bfp_path (bfp_h hd) ℓ u (k * w.length + w.length) = _
          rw [bfp_path_add]
          have hℓshift : (fun i => ℓ (k * w.length + i)) = ℓ := by
            funext i
            show bfp_letters w hw (k * w.length + i) = bfp_letters w hw i
            rw [add_comm]
            exact bfp_letters_add_mul w hw i k
          rw [hℓshift]
          exact bfp_path_length _ w hw _
        rw [h1, ih]
        simp [pow_succ']
    set M := k * w.length with hMdef
    have hMge : w.length ≤ M := by
      have h : 1 * w.length ≤ k * w.length :=
        Nat.mul_le_mul_right _ hk1
      simpa [hMdef] using h
    have hℓperiod : ∀ t, ℓ (t + M) = ℓ t :=
      fun t => bfp_letters_add_mul w hw t k
    have hVperiod : ∀ t, V (t + M) = V t := by
      intro t
      induction t with
      | zero =>
        simp only [zero_add]
        show V M = V 0
        rw [hMdef, hVmul k, hk]
        rfl
      | succ t ih =>
        have hidx : t + 1 + M = (t + M) + 1 := by ring
        rw [hidx, hVstep, ih, hVstep, hℓperiod t]
    -- h 步的边指标
    have hedge_exists : ∀ t, ∃ n, ∀ ε, ℓ t = Sum.inr ε →
        (ε = true ∧ V t = bfp_X d n ∧ V (t + 1) = bfp_Y d n) ∨
        (ε = false ∧ V t = bfp_Y d n ∧ V (t + 1) = bfp_X d n) := by
      intro t
      by_cases ht : ∃ ε, ℓ t = Sum.inr ε
      · obtain ⟨ε, hε⟩ := ht
        cases ε with
        | true =>
          obtain ⟨n, hn1, hn2⟩ := bfp_exists_edge hd (V t)
          exact ⟨n, fun ε hε' => Or.inl ⟨by
            have : ε = true := by
              have h := hε.symm.trans hε'
              exact (Sum.inr.inj h).symm
            exact this, hn1, by rw [hVstep, hε]; exact hn2⟩⟩
        | false =>
          obtain ⟨n, hn1, hn2⟩ := bfp_exists_edge_inv hd (V t)
          exact ⟨n, fun ε hε' => Or.inr ⟨by
            have : ε = false := by
              have h := hε.symm.trans hε'
              exact (Sum.inr.inj h).symm
            exact this, hn1, by rw [hVstep, hε]; exact hn2⟩⟩
      · exact ⟨0, fun ε hε => absurd ⟨ε, hε⟩ ht⟩
    choose edgeIdx hedge using hedge_exists
    have hedge_period : ∀ t, (∃ ε, ℓ t = Sum.inr ε)
        → edgeIdx (t + M) = edgeIdx t := by
      intro t ht
      obtain ⟨ε, hε⟩ := ht
      have h1 := hedge (t + M) ε (by rw [hℓperiod]; exact hε)
      have h2 := hedge t ε hε
      rw [hVperiod t, show t + M + 1 = (t + 1) + M by ring,
        hVperiod (t + 1)] at h1
      rcases h1 with ⟨-, h1a, h1b⟩ | ⟨-, h1a, h1b⟩ <;>
        rcases h2 with ⟨-, h2a, h2b⟩ | ⟨-, h2a, h2b⟩
      · exact bfp_X_injective hd (h1a.symm.trans h2a)
      · exact absurd ⟨h1a.symm.trans h2a, h1b.symm.trans h2b⟩
          (bfp_not_swap hd)
      · exact absurd ⟨h2a.symm.trans h1a, h2b.symm.trans h1b⟩
          (bfp_not_swap hd)
      · exact bfp_Y_injective hd (h1a.symm.trans h2a)
    -- 窗口 [M,2M) 内最大边
    obtain ⟨t₀, ht₀S, ht₀max⟩ := Finset.exists_max_image
      ((Finset.Ico M (2 * M)).filter (fun t => ∃ ε, ℓ t = Sum.inr ε))
      edgeIdx
      ⟨pre.length + M, by
        simp only [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, ε₀, ?_⟩
        rw [hℓperiod]
        exact hℓpre⟩
    obtain ⟨ht₀Ico, ht₀h⟩ := Finset.mem_filter.mp ht₀S
    obtain ⟨ht₀ge, ht₀lt⟩ := Finset.mem_Ico.mp ht₀Ico
    obtain ⟨εt₀, hεt₀⟩ := ht₀h
    set n := edgeIdx t₀ with hndef
    have hmax : ∀ j, (∃ ε, ℓ j = Sum.inr ε) → M ≤ j → j < 2 * M
        → edgeIdx j ≤ n := by
      intro j hj hj1 hj2
      exact ht₀max j (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨hj1, hj2⟩, hj⟩)
    have hstep_le : ∀ j, (∃ ε, ℓ j = Sum.inr ε)
        → M - w.length ≤ j → j < 2 * M + w.length → edgeIdx j ≤ n := by
      intro j hj hj1 hj2
      by_cases hjM : j < M
      · have h := hmax (j + M) (by rw [hℓperiod]; exact hj)
          (by omega) (by omega)
        rwa [hedge_period j hj] at h
      · by_cases hj2M : j < 2 * M
        · exact hmax j hj (by omega) hj2M
        · have h := hmax (j - M) (by
            have hℓ : ℓ (j - M + M) = ℓ (j - M) := hℓperiod (j - M)
            rw [Nat.sub_add_cancel (by omega : M ≤ j)] at hℓ
            rw [← hℓ]; exact hj) (by omega) (by omega)
          have hper : edgeIdx (j - M + M) = edgeIdx (j - M) :=
            hedge_period (j - M) (by
              have hℓ : ℓ (j - M + M) = ℓ (j - M) := hℓperiod (j - M)
              rw [Nat.sub_add_cancel (by omega : M ≤ j)] at hℓ
              rw [← hℓ]; exact hj)
          rw [Nat.sub_add_cancel (by omega : M ≤ j)] at hper
          rw [hper]; exact h
    -- 端点落在 D_n ∪ {a_n,b_n}
    have hendpoint_mem : ∀ j, (∃ ε, ℓ j = Sum.inr ε) → edgeIdx j ≤ n
        → V j ∈ insert (bfp_A d n) (insert (bfp_B d n) (bfp_D d n))
          ∧ V (j + 1) ∈ insert (bfp_A d n)
              (insert (bfp_B d n) (bfp_D d n)) := by
      intro j hj hle
      obtain ⟨ε, hε⟩ := hj
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hmem := bfp_endpoints_mem_D (d := d) hlt
        rcases hedge j ε hε with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2]
        · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem.1),
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem.2)⟩
        · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem.2),
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem.1)⟩
      · rcases hedge j ε hε with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;>
          rw [heq] at h1 h2 <;> rw [h1, h2] <;>
          rcases bfp_endpoints (d := d) n with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
          simp [e1, e2]
    have hedge_eq_of_B : ∀ j, (∃ ε, ℓ j = Sum.inr ε) → edgeIdx j ≤ n
        → (V j = bfp_B d n ∨ V (j + 1) = bfp_B d n) → edgeIdx j = n := by
      intro j hj hle hB
      by_contra hne
      have hlt : edgeIdx j < n := lt_of_le_of_ne hle hne
      obtain ⟨ε, hε⟩ := hj
      have hmem := bfp_endpoints_mem_D (d := d) hlt
      rcases hedge j ε hε with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;>
        rcases hB with hB | hB
      · exact bfp_B_not_mem_D hd n ((h1.symm.trans hB) ▸ hmem.1)
      · exact bfp_B_not_mem_D hd n ((h2.symm.trans hB) ▸ hmem.2)
      · exact bfp_B_not_mem_D hd n ((h1.symm.trans hB) ▸ hmem.2)
      · exact bfp_B_not_mem_D hd n ((h2.symm.trans hB) ▸ hmem.1)
    -- 同边反向穿越 ⇒ 字母互逆
    have hsign : ∀ s t εs εt, ℓ s = Sum.inr εs → ℓ t = Sum.inr εt
        → edgeIdx s = n → edgeIdx t = n
        → V (s + 1) = bfp_B d n → V t = bfp_B d n → εt = !εs := by
      intro s t εs εt hs ht hes het hVs hVt
      rcases hedge s εs hs with ⟨hεs, h1, h2⟩ | ⟨hεs, h1, h2⟩ <;>
        rw [hes] at h1 h2 <;>
        rcases hedge t εt ht with ⟨hεt, h3, h4⟩ | ⟨hεt, h3, h4⟩ <;>
        rw [het] at h3 h4 <;> rw [hεs, hεt]
      · exact absurd ((h3.symm.trans hVt).trans (h2.symm.trans hVs).symm)
          (bfp_X_ne_Y hd n)
      · rfl
      · rfl
      · exact absurd ((h2.symm.trans hVs).trans (h3.symm.trans hVt).symm)
          (bfp_X_ne_Y hd n)
    -- 最大边指标 < N
    have hnN : n < N := by
      by_contra hnN
      push_neg at hnN
      have hBend : V t₀ = bfp_B d n ∨ V (t₀ + 1) = bfp_B d n := by
        rcases hedge t₀ εt₀ hεt₀ with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;>
          rw [h1, h2] <;>
          rcases bfp_endpoints n with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
          rw [e1, e2] <;> tauto
      by_cases hBterm : V (t₀ + 1) = bfp_B d n
      · -- 向前到下一个 h 步
        have hex : ∃ δ, 1 ≤ δ ∧ (∃ ε, ℓ (t₀ + δ) = Sum.inr ε) := by
          refine ⟨w.length, hw, εt₀, ?_⟩
          show bfp_letters w hw (t₀ + w.length) = Sum.inr εt₀
          rw [bfp_letters_period]
          exact hεt₀
        set δ := Nat.find hex with hδdef
        have hδ1 : 1 ≤ δ := (Nat.find_spec hex).1
        have hδh : ∃ ε, ℓ (t₀ + δ) = Sum.inr ε := (Nat.find_spec hex).2
        have hδle : δ ≤ w.length := Nat.find_min' hex ⟨hw, εt₀, by
          show bfp_letters w hw (t₀ + w.length) = Sum.inr εt₀
          rw [bfp_letters_period]; exact hεt₀⟩
        have hδmin : ∀ s, 1 ≤ s → s < δ
            → ¬ ∃ ε, ℓ (t₀ + s) = Sum.inr ε :=
          fun s hs1 hsδ hs => Nat.find_min hex hsδ ⟨hs1, hs⟩
        have hδ2 : δ ≤ 2 := by
          by_contra hgt
          push_neg at hgt
          have h1 := hδmin 1 le_rfl (by omega)
          have h2 := hδmin 2 (by omega) (by omega)
          cases hℓ1 : ℓ (t₀ + 1) with
          | inr ε => exact h1 ⟨ε, hℓ1⟩
          | inl a =>
            cases hℓ2 : ℓ (t₀ + 2) with
            | inr ε => exact h2 ⟨ε, hℓ2⟩
            | inl b =>
              exact hnoGG (t₀ + 1) a b hℓ1 (by
                have hidx : t₀ + 1 + 1 = t₀ + 2 := by ring
                rw [hidx]; exact hℓ2)
        have hj_le : edgeIdx (t₀ + δ) ≤ n :=
          hstep_le _ hδh (by omega) (by omega)
        rcases (by omega : δ = 1 ∨ δ = 2) with hδeq | hδeq
        · rw [hδeq] at hδh hj_le
          obtain ⟨εj, hεj⟩ := hδh
          have heq : edgeIdx (t₀ + 1) = n :=
            hedge_eq_of_B _ ⟨εj, hεj⟩ hj_le (Or.inl hBterm)
          have hsign' := hsign t₀ (t₀ + 1) εt₀ εj hεt₀ hεj rfl heq
            hBterm hBterm
          exact hnoInv t₀ εt₀ hεt₀ (by rw [hsign'] at hεj; exact hεj)
        · rw [hδeq] at hδh hj_le
          have h1 := hδmin 1 le_rfl (by omega)
          cases hℓ1 : ℓ (t₀ + 1) with
          | inr ε => exact h1 ⟨ε, hℓ1⟩
          | inl a =>
            have hVj : V (t₀ + 2) = (a : Equiv.Perm ℕ) (bfp_B d n) := by
              have hidx : t₀ + 2 = (t₀ + 1) + 1 := by ring
              rw [hidx, hVstep, hℓ1, hBterm]
              rfl
            have hmem := (hendpoint_mem _ hδh hj_le).1
            rw [hVj] at hmem
            have hstar := bfp_star (d := d)
              (bfp_K_mono d hnN (hN₁' _ (bfp_letters_mem w hw _)
                a hℓ1).1)
            have hVB : (a : Equiv.Perm ℕ) (bfp_B d n) = bfp_B d n := by
              rcases Finset.mem_insert.mp hmem with h | h
              · exact absurd (h ▸ Finset.mem_insert_self _ _) hstar
              · rcases Finset.mem_insert.mp h with h | h
                · exact h
                · exact absurd (Finset.mem_insert_of_mem h) hstar
            exact (hN₂' _ (bfp_letters_mem w hw _) a hℓ1 n hnN).1 hVB
      · -- 向后到上一个 h 步
        have hBinit : V t₀ = bfp_B d n := hBend.resolve_right hBterm
        have hex : ∃ δ, 1 ≤ δ ∧ (∃ ε, ℓ (t₀ - δ) = Sum.inr ε) := by
          refine ⟨w.length, hw, εt₀, ?_⟩
          have hper : ℓ (t₀ - w.length + w.length) = ℓ (t₀ - w.length) :=
            bfp_letters_period w hw _
          rw [Nat.sub_add_cancel (by omega : w.length ≤ t₀)] at hper
          rw [← hper]
          exact hεt₀
        set δ := Nat.find hex with hδdef
        have hδ1 : 1 ≤ δ := (Nat.find_spec hex).1
        have hδh : ∃ ε, ℓ (t₀ - δ) = Sum.inr ε := (Nat.find_spec hex).2
        have hδle : δ ≤ w.length := Nat.find_min' hex ⟨hw, εt₀, by
          have hper : ℓ (t₀ - w.length + w.length) = ℓ (t₀ - w.length) :=
            bfp_letters_period w hw _
          rw [Nat.sub_add_cancel (by omega : w.length ≤ t₀)] at hper
          rw [← hper]
          exact hεt₀⟩
        have hδmin : ∀ s, 1 ≤ s → s < δ
            → ¬ ∃ ε, ℓ (t₀ - s) = Sum.inr ε :=
          fun s hs1 hsδ hs => Nat.find_min hex hsδ ⟨hs1, hs⟩
        have hδ2 : δ ≤ 2 := by
          by_contra hgt
          push_neg at hgt
          have h1 := hδmin 1 le_rfl (by omega)
          have h2 := hδmin 2 (by omega) (by omega)
          cases hℓ1 : ℓ (t₀ - 2) with
          | inr ε => exact h2 ⟨ε, hℓ1⟩
          | inl a =>
            cases hℓ2 : ℓ (t₀ - 1) with
            | inr ε => exact h1 ⟨ε, hℓ2⟩
            | inl b =>
              exact hnoGG (t₀ - 2) a b hℓ1 (by
                have hidx : t₀ - 2 + 1 = t₀ - 1 := by omega
                rw [hidx]; exact hℓ2)
        have hj_le : edgeIdx (t₀ - δ) ≤ n :=
          hstep_le _ hδh (by omega) (by omega)
        rcases (by omega : δ = 1 ∨ δ = 2) with hδeq | hδeq
        · rw [hδeq] at hδh hj_le
          obtain ⟨εj, hεj⟩ := hδh
          have hVj : V (t₀ - 1 + 1) = bfp_B d n := by
            have hidx : t₀ - 1 + 1 = t₀ := by omega
            rw [hidx]; exact hBinit
          have heq : edgeIdx (t₀ - 1) = n :=
            hedge_eq_of_B _ ⟨εj, hεj⟩ hj_le (Or.inr hVj)
          have hsign' := hsign (t₀ - 1) t₀ εj εt₀ hεj hεt₀ heq rfl
            hVj hBinit
          exact hnoInv (t₀ - 1) εj hεj (by
            have hidx : t₀ - 1 + 1 = t₀ := by omega
            rw [hidx, ← hsign']
            exact hεt₀)
        · rw [hδeq] at hδh hj_le
          have h1 := hδmin 1 le_rfl (by omega)
          cases hℓ1 : ℓ (t₀ - 1) with
          | inr ε => exact h1 ⟨ε, hℓ1⟩
          | inl a =>
            have hVj : V (t₀ - 2 + 1)
                = ((a : Equiv.Perm ℕ))⁻¹ (bfp_B d n) := by
              have hstep : V t₀ = (a : Equiv.Perm ℕ) (V (t₀ - 2 + 1)) := by
                have hidx : t₀ = (t₀ - 1) + 1 := by omega
                conv_lhs => rw [hidx]
                rw [hVstep, hℓ1]
                have hidx2 : t₀ - 1 = t₀ - 2 + 1 := by omega
                rw [hidx2]
                rfl
              rw [hBinit] at hstep
              have h := congrArg (((a : Equiv.Perm ℕ))⁻¹ : Equiv.Perm ℕ) hstep
              rw [← Equiv.Perm.mul_apply, inv_mul_cancel] at h
              simpa using h.symm
            have hmem := (hendpoint_mem _ hδh hj_le).2
            rw [hVj] at hmem
            have hstar := bfp_star (d := d)
              (bfp_K_mono d hnN (hN₁' _ (bfp_letters_mem w hw _)
                a hℓ1).2)
            have hVB : ((a : Equiv.Perm ℕ))⁻¹ (bfp_B d n)
                = bfp_B d n := by
              rcases Finset.mem_insert.mp hmem with h | h
              · exact absurd (h ▸ Finset.mem_insert_self _ _) hstar
              · rcases Finset.mem_insert.mp h with h | h
                · exact h
                · exact absurd (Finset.mem_insert_of_mem h) hstar
            exact (hN₂' _ (bfp_letters_mem w hw _) a hℓ1 n hnN).2 hVB
    -- 结论：eval pre u 落在指标 <N 的边端点集
    have hpre_le : edgeIdx pre.length ≤ n := by
      have h := hmax (pre.length + M) (by rw [hℓperiod]; exact ⟨ε₀, hℓpre⟩)
        (by omega) (by omega)
      rwa [hedge_period _ ⟨ε₀, hℓpre⟩] at h
    have hVpre : V pre.length
        ∈ ⋃ i ∈ Finset.range N, ({bfp_X d i, bfp_Y d i} : Set ℕ) := by
      rcases hedge pre.length ε₀ hℓpre with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;>
        rw [h1]
      · exact Set.mem_biUnion (x := edgeIdx pre.length)
          (Finset.mem_range.mpr (by omega)) (by simp)
      · exact Set.mem_biUnion (x := edgeIdx pre.length)
          (Finset.mem_range.mpr (by omega)) (by simp)
    have hVpre_eq : V pre.length = bfp_eval (bfp_h hd) pre u := by
      show bfp_path (bfp_h hd) ℓ u pre.length = _
      rw [bfp_path_take _ w hw u hpre_lt.le]
      congr 2
      rw [hw_eq]
      simp
    exact ⟨bfp_eval (bfp_h hd) pre u, hVpre_eq ▸ hVpre, by
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel]
      rfl⟩

/-- 共轭保持 Per 有限性。 -/
theorem bfp_Per_conj_finite {x v : Equiv.Perm ℕ}
    (h : (bfp_Per (v * x * v⁻¹)).Finite) : (bfp_Per x).Finite := by
  apply Set.Finite.subset (h.image ((v⁻¹ : Equiv.Perm ℕ)))
  intro u hu
  obtain ⟨k, hk, hku⟩ := hu
  refine ⟨v u, ⟨k, hk, ?_⟩, by rw [← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl⟩
  have hpow : ∀ k, (v * x * v⁻¹) ^ k = v * x ^ k * v⁻¹ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      group
  rw [hpow k]
  simp [Equiv.Perm.mul_apply, hku]

/-- 两字母词 [G 字母, h 字母] 循环既约。 -/
theorem bfp_reduced_pair {a : G} (ha : a ≠ 1) (ε : Bool) :
    bfp_Reduced [Sum.inl a, Sum.inr ε] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro pre a' post h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    rcases pre with _ | ⟨x, pre⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq,
        Sum.inl.injEq] at h
      exact h.1 ▸ ha
    · rcases pre with _ | ⟨y, pre⟩
      · have hpost : post = [] := by
          cases post with
          | nil => rfl
          | cons z post =>
            simp only [List.length_cons] at hlen; omega
        subst hpost
        simp at h
      · simp only [List.length_cons] at hlen; omega
  · intro pre a' b' post h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    rcases pre with _ | ⟨x, pre⟩
    · simp at h
    · simp only [List.length_cons] at hlen; omega
  · intro pre ε' post h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    rcases pre with _ | ⟨x, pre⟩
    · simp at h
    · simp only [List.length_cons] at hlen; omega
  · intro mid a' b' h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hmid : mid = [] := by
      cases mid with
      | nil => rfl
      | cons z mid => simp only [List.length_cons] at hlen; omega
    subst hmid
    simp at h
  · intro mid ε' h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hmid : mid = [] := by
      cases mid with
      | nil => rfl
      | cons z mid => simp only [List.length_cons] at hlen; omega
    subst hmid
    simp at h

/-- 单字母词 [h] 循环既约。 -/
theorem bfp_reduced_singleton : bfp_Reduced ([Sum.inr true] : List (bfp_Ltr G)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro pre a post h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hpre : pre = [] := by
      cases pre with
      | nil => rfl
      | cons x pre => simp only [List.length_cons] at hlen; omega
    have hpost : post = [] := by
      cases post with
      | nil => rfl
      | cons x post => simp only [List.length_cons] at hlen; omega
    subst hpre; subst hpost
    simp at h
  · intro pre a b post h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  · intro pre ε post h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  · intro mid a b h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  · intro mid ε h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega

/-- §2 主定理：最终有界有限周期群有自由扩张 h，
既约词像 Per 有限（故典范映射 G*ℤ→S_∞ 单射），像有限周期且真包含 G。 -/
theorem bfp_main (hGfp : bfp_Fp G) (hGbound : bfp_Bounded G) :
    ∃ h : Equiv.Perm ℕ,
      G ≤ Subgroup.closure ((G : Set (Equiv.Perm ℕ)) ∪ {h}) ∧ h ∉ G ∧
      bfp_Fp (Subgroup.closure ((G : Set (Equiv.Perm ℕ)) ∪ {h})) ∧
      ∀ w : List (bfp_Ltr G), bfp_Reduced w → (∃ ε, Sum.inr ε ∈ w)
        → (bfp_Per (bfp_eval h w)).Finite ∧ bfp_eval h w ≠ 1 := by
  obtain ⟨d0, hd0⟩ := hGbound
  set d : ℕ → ℕ := fun j => max (d0 j) (j + 1) with hddef
  have hd : ∀ j, j < d j := fun j => lt_of_lt_of_le (Nat.lt_succ_self j)
    (le_max_right _ _)
  have hGcov : ∀ g ∈ G, ∃ n, g ∈ bfp_K d n := by
    intro g hg
    apply bfp_exists_mem_K _ hg
    intro g' hg'
    filter_upwards [hd0 g' hg'] with j hj
    exact lt_of_lt_of_le hj (le_max_left _ _)
  set h := bfp_h hd with hhdef
  have hword : ∀ w : List (bfp_Ltr G), bfp_Reduced w → (∃ ε, Sum.inr ε ∈ w)
      → (bfp_Per (bfp_eval h w)).Finite ∧ bfp_eval h w ≠ 1 := by
    intro w hred hcontains
    have hfin := bfp_key hd hGfp hGcov hred hcontains
    refine ⟨hfin, fun hev => ?_⟩
    rw [hev] at hfin
    have huniv : bfp_Per (1 : Equiv.Perm ℕ) = Set.univ :=
      Set.eq_univ_of_forall (fun u => ⟨1, le_refl 1, by simp⟩)
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  have hh_notin : h ∉ G := by
    intro hh
    by_cases hh1 : h = 1
    · have hfin := (hword [Sum.inr true] bfp_reduced_singleton
        ⟨true, by simp⟩).2
      simp [bfp_eval, bfp_apply, hh1] at hfin
    · have ha : (⟨h⁻¹, G.inv_mem hh⟩ : G) ≠ 1 := by
        intro hcon
        apply hh1
        have h2 : h⁻¹ = 1 := by
          have := congrArg (fun x : G => (x : Equiv.Perm ℕ)) hcon
          simpa using this
        exact inv_eq_one.mp h2
      have hfin := (hword [Sum.inl ⟨h⁻¹, G.inv_mem hh⟩, Sum.inr true]
        (bfp_reduced_pair ha true) ⟨true, by simp⟩).2
      simp [bfp_eval, bfp_apply] at hfin
  refine ⟨h, ?_, hh_notin, ?_, hword⟩
  · intro g hg
    exact Subgroup.subset_closure (Or.inl hg)
  · -- 像有限周期：极小共轭词论证
    intro x hx hx1
    have hexists : ∀ y ∈ Subgroup.closure
        ((G : Set (Equiv.Perm ℕ)) ∪ {h}), ∃ w : List (bfp_Ltr G), bfp_eval h w = y := by
      intro y hy
      induction hy using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with hy | hy
        · exact ⟨[Sum.inl ⟨y, hy⟩], by simp [bfp_eval, bfp_apply]⟩
        · rw [Set.mem_singleton_iff] at hy
          exact ⟨[Sum.inr true], by simp [bfp_eval, bfp_apply, hy]⟩
      | one => exact ⟨[], rfl⟩
      | mul y z _ _ ihy ihz =>
        obtain ⟨w1, hw1⟩ := ihy
        obtain ⟨w2, hw2⟩ := ihz
        exact ⟨w2 ++ w1, by rw [bfp_eval_append, hw1, hw2]⟩
      | inv y _ ihy =>
        obtain ⟨w, hw⟩ := ihy
        exact ⟨w.reverse.map bfp_linv, by
          rw [bfp_eval_reverse_map_linv, hw]⟩
    obtain ⟨w0, hw0⟩ := hexists x hx
    -- 对词长强归纳：手术缩短或既约
    have key : ∀ n, ∀ w : List (bfp_Ltr G), w.length = n
        → ∀ v, bfp_eval h w = v * x * v⁻¹ → (bfp_Per x).Finite := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro w hwlen v hv
        by_cases hred : bfp_Reduced w
        · by_cases hcontains : ∃ ε, Sum.inr ε ∈ w
          · have hfin := (hword w hred hcontains).1
            rw [hv] at hfin
            exact bfp_Per_conj_finite hfin
          · -- 无 h 字母：词长 ≤1
            push_neg at hcontains
            cases w with
            | nil =>
              exfalso
              apply hx1
              have h1 : (1 : Equiv.Perm ℕ) = v * x * v⁻¹ := hv
              have h2 : x = v⁻¹ * (v * x * v⁻¹) * v := by group
              rw [← h1] at h2
              simpa using h2
            | cons l w =>
              cases w with
              | nil =>
                cases l with
                | inr ε => exact absurd (show ∃ ε', Sum.inr ε' ∈ [Sum.inr ε] from ⟨ε, by simp⟩) (fun ⟨ε', hε'⟩ => hcontains ε' hε')
                | inl a =>
                  have ha : a ≠ 1 := hred.1 [] a [] rfl
                  have hfin : (bfp_Per (bfp_eval h [Sum.inl a])).Finite := by
                    simp only [bfp_eval, bfp_apply, mul_one]
                    exact hGfp (a : Equiv.Perm ℕ) a.2
                      (fun hcon => ha (Subtype.ext (by simpa using hcon)))
                  rw [hv] at hfin
                  exact bfp_Per_conj_finite hfin
              | cons l' w =>
                exfalso
                cases l with
                | inr ε => exact hcontains ε (by simp)
                | inl a =>
                  cases l' with
                  | inr ε => exact hcontains ε (by simp)
                  | inl b => exact hred.2.1 [] a b w rfl
        · have hfail : (∃ pre a post, w = pre ++ [Sum.inl a] ++ post
                ∧ a = 1)
              ∨ (∃ pre a b post, w = pre ++ [Sum.inl a, Sum.inl b] ++ post)
              ∨ (∃ pre ε post,
                w = pre ++ [Sum.inr ε, Sum.inr (!ε)] ++ post)
              ∨ (∃ mid a b, w = [Sum.inl a] ++ mid ++ [Sum.inl b])
              ∨ (∃ mid ε, w = [Sum.inr ε] ++ mid ++ [Sum.inr (!ε)]) := by
            by_contra hcon
            apply hred
            push_neg at hcon
            exact ⟨hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1,
              hcon.2.2.2.2⟩
          have heval3 : ∀ pre mid post : List (bfp_Ltr G),
              bfp_eval h (pre ++ mid ++ post)
                = bfp_eval h post * bfp_eval h mid * bfp_eval h pre := by
            intro pre mid post
            rw [bfp_eval_append, bfp_eval_append, mul_assoc]
          rcases hfail with ⟨pre, a, post, hw_eq, ha⟩
            | ⟨pre, a, b, post, hw_eq⟩
            | ⟨pre, ε, post, hw_eq⟩
            | ⟨mid, a, b, hw_eq⟩
            | ⟨mid, ε, hw_eq⟩
          · -- 删平凡 G 字母
            refine ih _ ?_ (pre ++ post) rfl v ?_
            · have hlt : (pre ++ post).length < w.length := by
                rw [hw_eq]
                simp only [List.length_append, List.length_cons,
                  List.length_nil]
                omega
              exact hlt.trans_eq hwlen
            · rw [bfp_eval_append, ← hv, hw_eq, heval3]
              simp [bfp_eval, bfp_apply, ha]
          · -- 合并相邻 G 字母
            refine ih _ ?_ (pre ++ [Sum.inl (b * a)] ++ post) rfl v ?_
            · have hlt : (pre ++ [Sum.inl (b * a)] ++ post).length < w.length := by
                rw [hw_eq]
                simp only [List.length_append, List.length_cons,
                  List.length_nil]
                omega
              exact hlt.trans_eq hwlen
            · rw [heval3, ← hv, hw_eq, heval3]
              congr 1
          · -- 消去相邻互逆 h 字母
            refine ih _ ?_ (pre ++ post) rfl v ?_
            · have hlt : (pre ++ post).length < w.length := by
                rw [hw_eq]
                simp only [List.length_append, List.length_cons,
                  List.length_nil]
                omega
              exact hlt.trans_eq hwlen
            · rw [bfp_eval_append, ← hv, hw_eq, heval3]
              cases ε <;> simp [bfp_eval, bfp_apply]
          · -- 首尾 G 字母：旋转合并
            refine ih _ ?_ (mid ++ [Sum.inl (a * b)]) rfl ((a : Equiv.Perm ℕ) * v) ?_
            · have hlt : (mid ++ [Sum.inl (a * b)]).length < w.length := by
                rw [hw_eq]
                simp only [List.length_append, List.length_cons,
                  List.length_nil]
                omega
              exact hlt.trans_eq hwlen
            · have hv' := hv
              rw [hw_eq, heval3] at hv'
              simp only [bfp_eval, bfp_apply, mul_one, one_mul] at hv'
              rw [bfp_eval_append]
              simp only [bfp_eval, bfp_apply, mul_one, one_mul, Subgroup.coe_mul]
              calc ((a : Equiv.Perm ℕ) * (b : Equiv.Perm ℕ))
                    * bfp_eval h mid
                  = (a : Equiv.Perm ℕ)
                    * ((b : Equiv.Perm ℕ) * bfp_eval h mid
                      * (a : Equiv.Perm ℕ)) * (a : Equiv.Perm ℕ)⁻¹ := by
                    group
                _ = (a : Equiv.Perm ℕ) * v * x
                    * ((a : Equiv.Perm ℕ) * v)⁻¹ := by
                    rw [hv']; group
          · -- 首尾互逆 h 字母：旋转消去
            refine ih _ ?_ mid rfl (bfp_apply h (Sum.inr ε : bfp_Ltr G) * v) ?_
            · have hlt : mid.length < w.length := by
                rw [hw_eq]
                simp only [List.length_append, List.length_cons,
                  List.length_nil]
                omega
              exact hlt.trans_eq hwlen
            · have hv' := hv
              rw [hw_eq, heval3] at hv'
              simp only [bfp_eval, mul_one, one_mul] at hv'
              have hinv : bfp_apply h (Sum.inr (!ε) : bfp_Ltr G)
                  = (bfp_apply h (Sum.inr ε : bfp_Ltr G))⁻¹ := by
                cases ε <;> simp [bfp_apply]
              rw [hinv] at hv'
              calc bfp_eval h mid
                  = bfp_apply h (Sum.inr ε : bfp_Ltr G)
                    * ((bfp_apply h (Sum.inr ε : bfp_Ltr G))⁻¹
                      * bfp_eval h mid
                      * bfp_apply h (Sum.inr ε : bfp_Ltr G))
                    * (bfp_apply h (Sum.inr ε : bfp_Ltr G))⁻¹ := by
                    group
                _ = bfp_apply h (Sum.inr ε : bfp_Ltr G) * v * x
                    * (bfp_apply h (Sum.inr ε : bfp_Ltr G) * v)⁻¹ := by
                    rw [hv']; group
    exact key w0.length w0 rfl 1 (by rw [hw0]; simp)

/-! ## §3 后果 -/

/-- 不存在最终有界的极大有限周期群（Q4.7 否定回答）。 -/
theorem bfp_no_maximal_bounded (hGfp : bfp_Fp G) (hGbound : bfp_Bounded G)
    (hmax : ∀ H : Subgroup (Equiv.Perm ℕ), bfp_Fp H → G ≤ H → H = G) :
    False := by
  obtain ⟨h, hle, hhnotin, hHfp, -⟩ := bfp_main hGfp hGbound
  have heq := hmax _ hHfp hle
  apply hhnotin
  rw [← heq]
  exact Subgroup.subset_closure (Or.inr rfl)

/-- 不存在可数极大有限周期群。 -/
theorem bfp_no_maximal_countable [Countable G] (hGfp : bfp_Fp G)
    (hmax : ∀ H : Subgroup (Equiv.Perm ℕ), bfp_Fp H → G ≤ H → H = G) :
    False :=
  bfp_no_maximal_bounded hGfp bfp_bounded_of_countable hmax

/-- 不存在被坐标像有限集列覆盖的极大有限周期群
（原文 σ-紧情形的代数形式）。 -/
theorem bfp_no_maximal_cover (hGfp : bfp_Fp G)
    {L : ℕ → Set (Equiv.Perm ℕ)}
    (hcov : ∀ g ∈ G, ∃ n, g ∈ L n)
    (hfin : ∀ n a, {x | ∃ g ∈ L n, g a = x}.Finite)
    (hmax : ∀ H : Subgroup (Equiv.Perm ℕ), bfp_Fp H → G ≤ H → H = G) :
    False :=
  bfp_no_maximal_bounded hGfp (bfp_bounded_of_cover hcov hfin) hmax

/-- 极大有限周期扩张存在（Zorn，链并仍有限周期）。 -/
theorem bfp_exists_maximal (hGfp : bfp_Fp G) :
    ∃ H : Subgroup (Equiv.Perm ℕ), bfp_Fp H ∧ G ≤ H
      ∧ ∀ K : Subgroup (Equiv.Perm ℕ), bfp_Fp K → H ≤ K → K = H := by
  obtain ⟨H, hGH, hHmax⟩ :=
    zorn_le_nonempty₀
      {H : Subgroup (Equiv.Perm ℕ) | bfp_Fp H ∧ G ≤ H}
      (fun c hc hchain y hy => by
        refine ⟨sSup c, ⟨?_, ?_⟩, fun H hH => le_sSup hH⟩
        · intro x hx hx1
          rw [Subgroup.mem_sSup_of_directedOn ⟨y, hy⟩
            hchain.directedOn] at hx
          obtain ⟨H, hHc, hxH⟩ := hx
          exact (hc hHc).1 x hxH hx1
        · exact le_trans (hc hy).2 (le_sSup hy))
      G ⟨hGfp, le_rfl⟩
  refine ⟨H, hHmax.1.1, hGH, fun K hKfp hHK => ?_⟩
  exact le_antisymm
    (hHmax.2 ⟨hKfp, le_trans hGH hHK⟩ hHK) hHK

/-- 有界生成族（对逆封闭）生成的群最终有界：
复合界 d^{∘(j+1)}(j)（§3 第三条迭代的关键步）。 -/
theorem bfp_bounded_closure_of_bounded_family
    {S : Set (Equiv.Perm ℕ)}
    (hS : ∃ d : ℕ → ℕ, ∀ g ∈ S, ∀ᶠ j in cofinite, g j < d j)
    (hSinv : ∀ g ∈ S, g⁻¹ ∈ S) :
    bfp_Bounded (Subgroup.closure S) := by
  obtain ⟨d0, hd0⟩ := hS
  -- 放大为单调且处处大于恒等的界
  set d : ℕ → ℕ := fun j =>
    (Finset.range (j + 1)).sup (fun i => max (d0 i) (i + 1)) with hddef
  have hd_mono : Monotone d := by
    intro a b hab
    apply Finset.sup_le
    intro i hi
    show max (d0 i) (i + 1)
      ≤ (Finset.range (b + 1)).sup (fun i => max (d0 i) (i + 1))
    exact Finset.le_sup (f := fun i => max (d0 i) (i + 1))
      (Finset.mem_range.mpr (by
        simp only [Finset.mem_range] at hi; omega))
  have hd_gt : ∀ j, j < d j := by
    intro j
    have hle := Finset.le_sup (f := fun i => max (d0 i) (i + 1))
      (Finset.mem_range.mpr (by omega : j < j + 1))
    have h2 : j + 1 ≤ max (d0 j) (j + 1) := le_max_right _ _
    show j < (Finset.range (j + 1)).sup (fun i => max (d0 i) (i + 1))
    omega
  have hd_bound : ∀ g ∈ S, ∀ᶠ j in cofinite, g j ≤ d j := by
    intro g hg
    filter_upwards [hd0 g hg] with j hj
    have hle := Finset.le_sup (f := fun i => max (d0 i) (i + 1))
      (Finset.mem_range.mpr (by omega : j < j + 1))
    have h2 : d0 j ≤ max (d0 j) (j + 1) := le_max_left _ _
    show g j ≤ (Finset.range (j + 1)).sup (fun i => max (d0 i) (i + 1))
    omega
  have hd_iter_mono : ∀ r, Monotone d^[r] := by
    intro r
    induction r with
    | zero => exact monotone_id
    | succ r ih =>
      rw [Function.iterate_succ]
      exact ih.comp hd_mono
  have hcomp : ∀ (g₁ g₂ : Equiv.Perm ℕ) (r₁ r₂ : ℕ),
      (∀ᶠ j in cofinite, g₁ j ≤ d^[r₁] j)
      → (∀ᶠ j in cofinite, g₂ j ≤ d^[r₂] j)
      → ∀ᶠ j in cofinite, (g₁ * g₂) j ≤ d^[r₁ + r₂] j := by
    intro g₁ g₂ r₁ r₂ h1 h2
    -- g₂ j → ∞：{j | g₂ j < N} 有限
    have htend : ∀ N, ∀ᶠ j in cofinite, N ≤ g₂ j := by
      intro N
      rw [eventually_cofinite]
      apply Set.Finite.subset
        ((Finset.finite_toSet (Finset.range N)).preimage
          (Equiv.injective g₂).injOn)
      intro j hj
      simp only [Set.mem_setOf_eq, not_le] at hj
      exact Finset.mem_range.mpr hj
    obtain ⟨N, hN⟩ := (eventually_cofinite.mp h1).bddAbove
    filter_upwards [h2, htend (N + 1)] with j hj2 hjN
    have h1j : g₁ (g₂ j) ≤ d^[r₁] (g₂ j) := by
      by_contra hcon
      have hle := hN hcon
      omega
    calc (g₁ * g₂) j = g₁ (g₂ j) := rfl
      _ ≤ d^[r₁] (g₂ j) := h1j
      _ ≤ d^[r₁] (d^[r₂] j) := hd_iter_mono r₁ hj2
      _ = d^[r₁ + r₂] j := by
          rw [Function.iterate_add_apply]
  have hclaim : ∀ g ∈ Subgroup.closure S, ∃ r,
      (∀ᶠ j in cofinite, g j ≤ d^[r] j)
      ∧ (∀ᶠ j in cofinite, g⁻¹ j ≤ d^[r] j) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      exact ⟨1, by simpa using hd_bound g hg,
        by simpa using hd_bound g⁻¹ (hSinv g hg)⟩
    | one =>
      refine ⟨0, ?_, ?_⟩ <;> filter_upwards with j <;> simp
    | mul g₁ g₂ _ _ ih1 ih2 =>
      obtain ⟨r₁, h1, h1'⟩ := ih1
      obtain ⟨r₂, h2, h2'⟩ := ih2
      refine ⟨r₁ + r₂, hcomp g₁ g₂ r₁ r₂ h1 h2, ?_⟩
      have h := hcomp g₂⁻¹ g₁⁻¹ r₂ r₁ h2' h1'
      rw [add_comm r₂ r₁] at h
      rwa [mul_inv_rev]
    | inv g _ ih =>
      obtain ⟨r, h1, h2⟩ := ih
      exact ⟨r, h2, by rwa [inv_inv]⟩
  refine ⟨fun j => d^[j + 1] j, fun g hg => ?_⟩
  obtain ⟨r, hr, -⟩ := hclaim g hg
  have hiter : ∀ s t, d^[r] t < d^[r + s + 1] t := by
    intro s
    induction s with
    | zero =>
      intro t
      have : d^[r + 0 + 1] t = d (d^[r] t) := by
        have heq : r + 0 + 1 = r + 1 := by ring
        rw [heq, Function.iterate_succ_apply']
      rw [this]
      exact hd_gt _
    | succ s ih =>
      intro t
      have h1 := ih t
      have h2 : d^[r + s + 1] t < d^[r + (s + 1) + 1] t := by
        have heq : r + (s + 1) + 1 = (r + s + 1) + 1 := by ring
        conv_rhs => rw [heq, Function.iterate_succ_apply']
        exact hd_gt _
      exact lt_trans h1 h2
  filter_upwards [hr, Nat.cofinite_eq_atTop ▸ eventually_ge_atTop r]
    with j hj hjr
  have hlt := hiter (j - r) j
  have heq : r + (j - r) + 1 = j + 1 := by omega
  rw [heq] at hlt
  exact lt_of_le_of_lt hj hlt

open scoped Cardinal

/-- 界数 𝔟：无界函数族的最小基数（sInf 编码）。 -/
noncomputable def bfp_bounding_card : Cardinal :=
  sInf {κ | ∃ F : Set (ℕ → ℕ),
    (¬ ∃ d : ℕ → ℕ, ∀ f ∈ F, ∀ᶠ j in cofinite, f j < d j) ∧ #F = κ}

/-- 𝔞_fp：极大有限周期群的最小基数（sInf 编码）。 -/
noncomputable def bfp_a_fp_card : Cardinal :=
  sInf {κ | ∃ G : Subgroup (Equiv.Perm ℕ), bfp_Fp G
    ∧ (∀ H : Subgroup (Equiv.Perm ℕ), bfp_Fp H → G ≤ H → H = G)
    ∧ #G = κ}

/-- §3：𝔞_fp ≥ 𝔟。 -/
theorem bfp_b_le_a_fp : bfp_bounding_card ≤ bfp_a_fp_card := by
  unfold bfp_a_fp_card
  apply le_csInf
  · -- 极大有限周期群存在，故集合非空
    obtain ⟨H, hHfp, -, hHmax⟩ := bfp_exists_maximal (G := ⊥) (by
      intro g hg hg1
      exact absurd (Subgroup.mem_bot.mp hg) hg1)
    exact ⟨#H, H, hHfp, hHmax, rfl⟩
  · rintro κ ⟨G, hGfp, hmax, rfl⟩
    have hunbounded : ¬ ∃ d : ℕ → ℕ,
        ∀ f ∈ (fun g : Equiv.Perm ℕ => (g : ℕ → ℕ))
          '' (G : Set (Equiv.Perm ℕ)),
          ∀ᶠ j in cofinite, f j < d j := by
      rintro ⟨d, hd⟩
      exact bfp_no_maximal_bounded hGfp
        ⟨d, fun g hg => hd (g : ℕ → ℕ) ⟨g, hg, rfl⟩⟩ hmax
    calc bfp_bounding_card
        ≤ #((fun g : Equiv.Perm ℕ => (g : ℕ → ℕ))
          '' (G : Set (Equiv.Perm ℕ))) := by
          unfold bfp_bounding_card
          exact csInf_le ⟨0, by
            rintro _ ⟨F, -, rfl⟩
            exact zero_le⟩
            ⟨_, hunbounded, rfl⟩
      _ ≤ #(G : Set (Equiv.Perm ℕ)) := Cardinal.mk_image_le
      _ = #G := rfl

-- 注：§3 第三条（自由积 G * F_𝔟 的超限迭代）已组装于
-- BfpIteration1/2.lean 与 BfpIteration.lean（bfp_free_extension_b）：
-- 长度 𝔟 递推逐阶段用 bfp_main，词按最大指标音节化归约。

end Bfp
