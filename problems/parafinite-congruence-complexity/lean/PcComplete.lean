/-
形式化原文 §5（Σ⁰₃ 完全性归约与 S 不是 Fσ）。
空间 2^ω = ℕ → Bool、矩阵空间 (ℕ×ℕ) → Bool，均乘积拓扑（Bool 离散）。
-/
import PcDefs
import Mathlib.Topology.Constructions
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Data.Finset.Max

namespace ParafiniteCongruence

open Set Filter Topology

/-- 原文的 S：除有限多行外每行有无穷多 true。 -/
def pc_S : Set ((ℕ × ℕ) → Bool) :=
  {x | ∃ N, ∀ n ≥ N, ∀ J, ∃ j ≥ J, x (n, j) = true}

/-- 坐标取定值的集合是开集（求值映射连续、Bool 离散）。 -/
theorem pc_open_coord {ι : Type*} (a : ι) (b : Bool) :
    IsOpen {x : ι → Bool | x a = b} := by
  have h := (isOpen_discrete {b}).preimage
    (continuous_apply a : Continuous (fun x : ι → Bool => x a))
  convert h using 1
  ext x
  simp

/-- 开集中的点有有限坐标邻域：与之在有限集 I 上一致即在开集内。
    这是乘积拓扑基的直接推论，后文柱集与稠密性都靠它。 -/
theorem pc_fin_agree {ι : Type*} {U : Set (ι → Bool)} (hU : IsOpen U)
    {z : ι → Bool} (hz : z ∈ U) :
    ∃ I : Finset ι, ∀ w : ι → Bool, (∀ i ∈ I, w i = z i) → w ∈ U := by
  obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp hU z hz
  exact ⟨I, fun w hw => hsub (fun i hi => by rw [hw i hi]; exact (ht i hi).2)⟩

/-- 第 1 条：S 是 Σ⁰₃。把 ∀k ∀J 编码为 ⋂_i ⋂_{k≤i} ⋃_{j≥i}。 -/
theorem pc_S_sigma03 : Sigma03 pc_S := by
  refine ⟨fun N i => ⋂ k ∈ Finset.range (i + 1),
    ⋃ j ∈ {j | j ≥ i}, {x : (ℕ × ℕ) → Bool | x (N + k, j) = true}, ?_, ?_⟩
  · intro N i
    apply isOpen_biInter_finset
    intro k _
    apply isOpen_biUnion
    intro j _
    exact pc_open_coord _ _
  · ext x
    simp only [pc_S, mem_ofPred_eq, mem_iUnion, mem_iInter, Finset.mem_range]
    constructor
    · rintro ⟨N, hN⟩
      refine ⟨N, fun i k hk => ?_⟩
      obtain ⟨j, hj, hxj⟩ := hN (N + k) (Nat.le_add_right N k) i
      exact ⟨j, hj, hxj⟩
    · rintro ⟨N, hN⟩
      refine ⟨N, fun n hn J => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
      obtain ⟨j, hj, hxj⟩ := hN (max k J) k (by omega)
      exact ⟨j, le_trans (le_max_right k J) hj, hxj⟩


/-- 前缀柱 [z↾j]：前 j 位与 z 一致的点。 -/
def pc_cyl (z : ℕ → Bool) (j : ℕ) : Set (ℕ → Bool) :=
  {w | ∀ t < j, w t = z t}

theorem pc_cyl_self (z : ℕ → Bool) (j : ℕ) : z ∈ pc_cyl z j :=
  fun _ _ => rfl

theorem pc_cyl_mono {z : ℕ → Bool} {j j' : ℕ} (h : j ≤ j') :
    pc_cyl z j' ⊆ pc_cyl z j :=
  fun _ hw t ht => hw t (lt_of_lt_of_le ht h)

theorem pc_cyl_open (z : ℕ → Bool) (j : ℕ) : IsOpen (pc_cyl z j) := by
  have h : pc_cyl z j = ⋂ t ∈ Finset.range j, {w : ℕ → Bool | w t = z t} := by
    ext w
    simp [pc_cyl]
  rw [h]
  exact isOpen_biInter_finset fun t _ => pc_open_coord t (z t)

theorem pc_cyl_eq_of_agree {w z : ℕ → Bool} {j : ℕ}
    (h : ∀ t < j, w t = z t) : pc_cyl w j = pc_cyl z j := by
  ext u
  constructor <;> intro hu t ht <;> rw [hu t ht, h t ht]

/-- 原文的计数条件：柱 [z↾j] 已含于 U n i（一切 i < m）。 -/
def pc_good (U : ℕ → ℕ → Set (ℕ → Bool)) (n j m : ℕ) (z : ℕ → Bool) : Prop :=
  ∀ i < m, pc_cyl z j ⊆ U n i

section Ell

variable {U : ℕ → ℕ → Set (ℕ → Bool)}
  [∀ n j z m, Decidable (pc_good U n j m z)]

/-- 原文的 ℓ_{n,j}(z) = max{m ≤ j : 前缀柱含于 U n i（i<m）}。
    可判定性作为参数传入，主定理里由 Classical 提供，不用 noncomputable。 -/
def pc_ell (n j : ℕ) (z : ℕ → Bool) : ℕ :=
  Nat.findGreatest (fun m => pc_good U n j m z) j

theorem pc_ell_le (n j : ℕ) (z : ℕ → Bool) : pc_ell (U := U) n j z ≤ j :=
  Nat.findGreatest_le j

theorem pc_good_ell (n j : ℕ) (z : ℕ → Bool) :
    pc_good U n j (pc_ell (U := U) n j z) z :=
  Nat.findGreatest_spec (P := fun m => pc_good U n j m z) (Nat.zero_le j)
    (fun i hi => absurd hi (Nat.not_lt_zero i))

theorem pc_le_ell {n j m : ℕ} {z : ℕ → Bool} (hm : m ≤ j)
    (h : pc_good U n j m z) : m ≤ pc_ell (U := U) n j z :=
  Nat.le_findGreatest hm h

theorem pc_ell_mono (n : ℕ) (z : ℕ → Bool) {j j' : ℕ} (h : j ≤ j') :
    pc_ell (U := U) n j z ≤ pc_ell (U := U) n j' z :=
  pc_le_ell (le_trans (pc_ell_le n j z) h)
    (fun i hi => (pc_cyl_mono h).trans (pc_good_ell n j z i hi))

theorem pc_ell_congr {n j : ℕ} {w z : ℕ → Bool}
    (h : pc_cyl w j = pc_cyl z j) :
    pc_ell (U := U) n j w = pc_ell (U := U) n j z := by
  unfold pc_ell pc_good
  congr 1
  funext m
  rw [h]

/-- ℓ 无界 ⟺ z ∈ D_n = ⋂ i, U n i（原文核心观察）。 -/
theorem pc_ell_unbounded_iff (hU : ∀ n i, IsOpen (U n i)) (n : ℕ)
    (z : ℕ → Bool) :
    (∀ M, ∃ j, M ≤ pc_ell (U := U) n j z) ↔ z ∈ ⋂ i, U n i := by
  constructor
  · intro h
    rw [mem_iInter]
    intro i
    obtain ⟨j, hj⟩ := h (i + 1)
    exact pc_good_ell n j z i (by omega) (pc_cyl_self z j)
  · intro hz M
    rw [mem_iInter] at hz
    have hJ : ∀ i, ∃ J, pc_cyl z J ⊆ U n i := by
      intro i
      obtain ⟨I, hI⟩ := pc_fin_agree (hU n i) (hz i)
      refine ⟨I.sup id + 1, fun w hw => hI w fun t ht => hw t ?_⟩
      have : t ≤ I.sup id := Finset.le_sup (f := id) ht
      omega
    choose J hJ using hJ
    refine ⟨max M ((Finset.range M).sup J), pc_le_ell (le_max_left _ _) ?_⟩
    intro i hi
    refine (pc_cyl_mono ?_).trans (hJ i)
    exact le_trans (Finset.le_sup (Finset.mem_range.mpr hi)) (le_max_right _ _)

/-- 行内第 j 位：ℓ 严格增加（j = 0 时为 false，对应 ℓ₋₁ = 0 = ℓ₀）。 -/
def pc_incB (n j : ℕ) (z : ℕ → Bool) : Bool :=
  match j with
  | 0 => false
  | j + 1 => decide (pc_ell (U := U) n j z < pc_ell (U := U) n (j + 1) z)

/-- 行 n 无穷多 true ⟺ ℓ 无界（单调自然数列）。 -/
theorem pc_row_infinite_iff (n : ℕ) (z : ℕ → Bool) :
    (∀ J, ∃ j ≥ J, pc_incB (U := U) n j z = true) ↔
      ∀ M, ∃ j, M ≤ pc_ell (U := U) n j z := by
  constructor
  · intro h M
    induction M with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ M ih =>
      obtain ⟨j₀, hj₀⟩ := ih
      obtain ⟨j, hj, hinc⟩ := h (j₀ + 1)
      cases j with
      | zero => omega
      | succ j =>
        have hlt : pc_ell (U := U) n j z < pc_ell (U := U) n (j + 1) z := by
          simpa [pc_incB] using hinc
        exact ⟨j + 1, by
          have := pc_ell_mono (U := U) n z (show j₀ ≤ j by omega)
          omega⟩
  · intro h J
    obtain ⟨j, hj⟩ := h (pc_ell (U := U) n J z + 1)
    have hJj : J < j := by
      by_contra hc
      have := pc_ell_mono (U := U) n z (Nat.le_of_not_lt hc)
      omega
    have hex : ∃ t, J < t ∧ pc_ell (U := U) n J z < pc_ell (U := U) n t z :=
      ⟨j, hJj, by omega⟩
    obtain ⟨htJ, htlt⟩ := Nat.find_spec hex
    cases ht : Nat.find hex with
    | zero => omega
    | succ s =>
      rw [ht] at htJ htlt
      refine ⟨s + 1, by omega, ?_⟩
      have hle : pc_ell (U := U) n s z ≤ pc_ell (U := U) n J z := by
        by_contra hc
        push Not at hc
        have hle' := Nat.find_min' hex (m := s) ⟨by
          by_contra hsJ
          have hmono := pc_ell_mono (U := U) n z (Nat.le_of_not_lt hsJ)
          omega, hc⟩
        rw [ht] at hle'
        omega
      have hmono := pc_ell_mono (U := U) n z (show J ≤ s by omega)
      simp only [pc_incB, decide_eq_true_eq]
      omega

end Ell

section Reduction

variable {U : ℕ → ℕ → Set (ℕ → Bool)}
  [∀ n j z m, Decidable (pc_good U n j m z)]

/-- 归约映射：第 n 行取 k ≤ n 各行增加指示的或。
    这正是原文「换成前驱的有限并」使 D_n 递增的直接构造：
    第 n 行无穷多 true ⟺ 某个 k ≤ n 使 z ∈ D_k。 -/
def pc_f (z : ℕ → Bool) (p : ℕ × ℕ) : Bool :=
  decide (∃ k ≤ p.1, pc_incB (U := U) k p.2 z = true)

theorem pc_f_eq_true {z : ℕ → Bool} {n j : ℕ} :
    pc_f (U := U) z (n, j) = true ↔
      ∃ k ≤ n, pc_incB (U := U) k j z = true := by
  simp [pc_f]

/-- 第 n 行无穷多 true ⟺ ∃ k ≤ n, z ∈ D_k。 -/
theorem pc_f_row_iff (hU : ∀ n i, IsOpen (U n i)) (z : ℕ → Bool) (n : ℕ) :
    (∀ J, ∃ j ≥ J, pc_f (U := U) z (n, j) = true) ↔
      ∃ k ≤ n, z ∈ ⋂ i, U k i := by
  constructor
  · induction n with
    | zero =>
      intro h
      refine ⟨0, le_rfl, ?_⟩
      rw [← pc_ell_unbounded_iff hU 0 z, ← pc_row_infinite_iff 0 z]
      intro J
      obtain ⟨j, hj, hf⟩ := h J
      rw [pc_f_eq_true] at hf
      obtain ⟨k, hk, hinc⟩ := hf
      have : k = 0 := by omega
      subst this
      exact ⟨j, hj, hinc⟩
    | succ n ih =>
      intro h
      by_cases hrow : ∀ J, ∃ j ≥ J, pc_incB (U := U) (n + 1) j z = true
      · exact ⟨n + 1, le_rfl,
          (pc_ell_unbounded_iff hU (n + 1) z).mp
            ((pc_row_infinite_iff (n + 1) z).mp hrow)⟩
      · push Not at hrow
        obtain ⟨J₀, hJ₀⟩ := hrow
        obtain ⟨k, hk, hz⟩ := ih fun J => by
          obtain ⟨j, hj, hf⟩ := h (max J J₀)
          rw [pc_f_eq_true] at hf
          obtain ⟨k, hk, hinc⟩ := hf
          have hk' : k ≤ n := by
            by_contra hc
            have : k = n + 1 := by omega
            subst this
            exact hJ₀ j (le_trans (le_max_right J J₀) hj) hinc
          exact ⟨j, le_trans (le_max_left J J₀) hj,
            pc_f_eq_true.mpr ⟨k, hk', hinc⟩⟩
        exact ⟨k, le_trans hk (Nat.le_succ n), hz⟩
  · rintro ⟨k, hk, hz⟩ J
    have hrow := (pc_row_infinite_iff (U := U) k z).mpr
      ((pc_ell_unbounded_iff hU k z).mpr hz)
    obtain ⟨j, hj, hinc⟩ := hrow J
    exact ⟨j, hj, pc_f_eq_true.mpr ⟨k, hk, hinc⟩⟩

/-- f 连续：坐标 (n, j) 只依赖 z 的前 j 位，柱 [z↾j] 是其邻域。 -/
theorem pc_f_continuous : Continuous (pc_f (U := U)) := by
  rw [continuous_pi_iff]
  intro p
  rw [continuous_def]
  intro s _
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  refine ⟨pc_cyl z p.2, ?_, pc_cyl_open z p.2, pc_cyl_self z p.2⟩
  intro w hw
  have hfw : pc_f (U := U) w p = pc_f (U := U) z p := by
    obtain ⟨n, j⟩ := p
    have hinc : ∀ k, pc_incB (U := U) k j w = pc_incB (U := U) k j z := by
      intro k
      cases j with
      | zero => rfl
      | succ j =>
        have h1 : pc_cyl w (j + 1) = pc_cyl z (j + 1) :=
          pc_cyl_eq_of_agree hw
        have h2 : pc_cyl w j = pc_cyl z j :=
          pc_cyl_eq_of_agree fun t ht => hw t (by omega)
        simp only [pc_incB, pc_ell_congr h1, pc_ell_congr h2]
    simp [pc_f, hinc]
  show pc_f (U := U) w p ∈ s
  rw [hfw]
  exact hz

end Reduction

/-- 第 2 条：S 是 Σ⁰₃ 完全的——任一 Σ⁰₃ 集 D ⊆ 2^ω 都有连续归约到 S。 -/
theorem pc_S_complete (D : Set (ℕ → Bool)) (hD : Sigma03 D) :
    ∃ f : (ℕ → Bool) → ((ℕ × ℕ) → Bool),
      Continuous f ∧ D = f ⁻¹' pc_S := by
  obtain ⟨U, hU, rfl⟩ := hD
  haveI : ∀ n j z m, Decidable (pc_good U n j m z) :=
    fun _ _ _ _ => Classical.propDecidable _
  refine ⟨pc_f (U := U), pc_f_continuous, ?_⟩
  ext z
  simp only [mem_iUnion, mem_preimage, pc_S, mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, fun m hm J =>
      (pc_f_row_iff hU z m).mpr ⟨n, hm, hn⟩ J⟩
  · rintro ⟨N, hN⟩
    obtain ⟨k, -, hz⟩ := (pc_f_row_iff hU z N).mp (hN N le_rfl)
    exact ⟨k, hz⟩

/-- 每行无穷多 true 的矩阵集（原文的 comeager 集）。 -/
def pc_allRows : Set ((ℕ × ℕ) → Bool) :=
  {x | ∀ n J, ∃ j ≥ J, x (n, j) = true}

theorem pc_allRows_subset_S : pc_allRows ⊆ pc_S :=
  fun _ hx => ⟨0, fun n _ => hx n⟩

/-- 有限集 I 外总能找到任意大的列指标：取 j 大于 I 中一切第二坐标。 -/
theorem pc_exists_col_notMem (I : Finset (ℕ × ℕ)) (n J : ℕ) :
    ∃ j ≥ J, (n, j) ∉ I := by
  refine ⟨J + ∑ p ∈ I, (p.2 + 1), Nat.le_add_right J _, fun hmem => ?_⟩
  have hle : (J + ∑ p ∈ I, (p.2 + 1)) + 1 ≤ ∑ p ∈ I, (p.2 + 1) :=
    Finset.single_le_sum (f := fun p => p.2 + 1) (fun p _ => Nat.zero_le _) hmem
  omega

/-- ⋃_{j≥J} {x | x (n,j) = true} 开且稠密：有限赋值总可延拓。 -/
theorem pc_dense_open_row (n J : ℕ) :
    Dense (⋃ j ∈ {j | j ≥ J}, {x : (ℕ × ℕ) → Bool | x (n, j) = true}) ∧
      IsOpen (⋃ j ∈ {j | j ≥ J}, {x : (ℕ × ℕ) → Bool | x (n, j) = true}) := by
  refine ⟨?_, isOpen_biUnion fun j _ => pc_open_coord (n, j) true⟩
  rw [dense_iff_inter_open]
  intro V hV ⟨x, hxV⟩
  obtain ⟨I, hI⟩ := pc_fin_agree hV hxV
  obtain ⟨j, hjJ, hjI⟩ := pc_exists_col_notMem I n J
  refine ⟨Function.update x (n, j) true, hI _ fun p hp => ?_,
    mem_biUnion hjJ ?_⟩
  · exact Function.update_of_ne (fun h : p = (n, j) => hjI (h ▸ hp)) _ _
  · simp

/-- S 是 comeager：包含每行无穷多 true 的稠密 Gδ 集。
    矩阵空间的 Baire 实例由 Mathlib 的完全可度量化乘积实例给出。 -/
theorem pc_S_residual : pc_S ∈ residual ((ℕ × ℕ) → Bool) := by
  apply mem_of_superset _ pc_allRows_subset_S
  have hA : pc_allRows =
      ⋂ n, ⋂ J, ⋃ j ∈ {j | j ≥ J}, {x : (ℕ × ℕ) → Bool | x (n, j) = true} := by
    ext x
    simp [pc_allRows]
  rw [hA]
  rw [countable_iInter_mem]
  intro n
  rw [countable_iInter_mem]
  intro J
  obtain ⟨hd, ho⟩ := pc_dense_open_row n J
  exact residual_of_dense_Gδ ho.isGδ hd

/-- S 的闭子集内点空：任一有限赋值可延拓为每行只有有限多 true 的矩阵，
    即补集稠密。 -/
theorem pc_interior_eq_empty_of_closed_subset {F : Set ((ℕ × ℕ) → Bool)}
    (hFS : F ⊆ pc_S) : interior F = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨I, hI⟩ := pc_fin_agree isOpen_interior hx
  set y : (ℕ × ℕ) → Bool := fun p => if p ∈ I then x p else false with hy
  have hyF : y ∈ F :=
    interior_subset (hI y fun p hp => by simp [hy, hp])
  obtain ⟨N, hN⟩ := hFS hyF
  obtain ⟨j, hj, hyj⟩ := hN N le_rfl (∑ p ∈ I, (p.2 + 1))
  have hjI : (N, j) ∉ I := by
    intro hmem
    have hle : j + 1 ≤ ∑ p ∈ I, (p.2 + 1) :=
      Finset.single_le_sum (f := fun p => p.2 + 1) (fun p _ => Nat.zero_le _) hmem
    omega
  rw [hy] at hyj
  simp [hjI] at hyj

/-- 第 3 条：S 不是 Fσ（Σ⁰₂）。否则 S 为可数个 nowhere dense 闭集之并，
    即 meager，与 comeager 及 Baire 定理矛盾。 -/
theorem pc_S_not_sigma02 : ¬ Sigma02 pc_S := by
  rintro ⟨F, hF, hSeq⟩
  have hmeagre : IsMeagre pc_S := by
    rw [hSeq]
    apply isMeagre_iUnion
    intro n
    apply IsNowhereDense.isMeagre
    show interior (closure (F n)) = ∅
    rw [hF n |>.closure_eq]
    exact pc_interior_eq_empty_of_closed_subset (hSeq ▸ subset_iUnion F n)
  exact not_isMeagre_of_mem_residual pc_S_residual hmeagre

end ParafiniteCongruence
