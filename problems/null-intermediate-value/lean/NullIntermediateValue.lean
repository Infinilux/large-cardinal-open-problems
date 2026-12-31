/-
形式化范围：原文 Theorem 1（NIVP 不蕴含 Darboux），完全按原文路线：
Lemma 1 的丰富零测 Cantor 纤维——枚举有理端点开区间基，递归选取两两不交的
仿射 Cantor 集 K_i ⊆ I_i（前有限个之并闭且零测，故 I_i 内仍有空隙），
在 K_i 上以三进制数字交织编码 (u,v) ↦ g(u)，g : 2^ω → ℝ∖{0} 满射；
于是每 y≠0 在每非空开区间内的纤维含不可数零测集，f 有 NIVP；
f 永不取 0 却取正负值，故非 Darboux。
未做：Theorem 2–4、CIVP 比较、Baire 一类与 Sierpiński 集部分。
编码点集取仿射 Cantor 集内数字编码像的子集，见证集为不可数零测集
（原文见证为零测 Cantor 集，此处只需不可数零测，NIVP 定义所要求的强度）。
-/
import Mathlib.Topology.Instances.CantorSet
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

open MeasureTheory Set Cardinal
open scoped Classical

namespace Niv

/-- 严格介于：`y` 严格位于 `a` 与 `b` 之间。 -/
def niv_Between (y a b : ℝ) : Prop := (a < y ∧ y < b) ∨ (b < y ∧ y < a)

/-- NIVP（原文 §1 定义）：不可数零测目标集严格介于两端点值之间时，
输入区间内有不可数零测集映入目标集。 -/
def niv_Nivp (f : ℝ → ℝ) : Prop :=
  ∀ p q : ℝ, p < q → f p ≠ f q → ∀ N : Set ℝ, ¬ N.Countable →
    volume N = 0 → (∀ y ∈ N, niv_Between y (f p) (f q)) →
    ∃ N₁ : Set ℝ, ¬ N₁.Countable ∧ volume N₁ = 0 ∧ N₁ ⊆ Ioo p q ∧ f '' N₁ ⊆ N

/-- Darboux 性质：普通介值性。 -/
def niv_Darboux (f : ℝ → ℝ) : Prop :=
  ∀ p q : ℝ, p < q → ∀ y : ℝ, niv_Between y (f p) (f q) →
    ∃ x ∈ Icc p q, f x = y

/-! ## Cantor 集零测 -/

/-- 预 Cantor 集测度界：μ(preCantorSet n) ≤ (2/3)ⁿ。 -/
lemma niv_pre_volume_le (n : ℕ) :
    volume (preCantorSet n) ≤ ENNReal.ofReal ((2 / 3) ^ n) := by
  induction n with
  | zero => simp [Real.volume_Icc]
  | succ n ih =>
    have h₁ : (· / 3) '' preCantorSet n = (3 * ·) ⁻¹' preCantorSet n := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        show 3 * (y / 3) ∈ preCantorSet n
        have : 3 * (y / 3) = y := by ring
        rwa [this]
      · intro hx; exact ⟨3 * x, hx, by ring⟩
    have h₂ : (fun x => (2 + x) / 3) '' preCantorSet n
        = (3 * ·) ⁻¹' ((· + (-2)) ⁻¹' preCantorSet n) := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        show 3 * ((2 + y) / 3) + -2 ∈ preCantorSet n
        have : 3 * ((2 + y) / 3) + -2 = y := by ring
        rwa [this]
      · intro hx
        refine ⟨3 * x + -2, hx, by ring⟩
    have e₁ : volume ((· / 3) '' preCantorSet n)
        = ENNReal.ofReal (1 / 3) * volume (preCantorSet n) := by
      rw [h₁, Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0)]
      norm_num
    have e₂ : volume ((fun x => (2 + x) / 3) '' preCantorSet n)
        = ENNReal.ofReal (1 / 3) * volume (preCantorSet n) := by
      rw [h₂, Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0),
        measure_preimage_add_right]
      norm_num
    calc volume (preCantorSet (n + 1))
        ≤ volume ((· / 3) '' preCantorSet n)
          + volume ((fun x => (2 + x) / 3) '' preCantorSet n) := by
          rw [preCantorSet_succ]; exact measure_union_le _ _
      _ = ENNReal.ofReal (2 / 3) * volume (preCantorSet n) := by
          rw [e₁, e₂, ← add_mul]
          congr 1
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
      _ ≤ ENNReal.ofReal (2 / 3) * ENNReal.ofReal ((2 / 3) ^ n) :=
          by gcongr
      _ = ENNReal.ofReal ((2 / 3) ^ (n + 1)) := by
          rw [← ENNReal.ofReal_mul (by norm_num), pow_succ']

/-- 三分 Cantor 集零测。 -/
lemma niv_cantor_volume : volume cantorSet = 0 := by
  refine le_antisymm ?_ bot_le
  by_contra h
  push Not at h
  have hle : volume cantorSet ≤ 1 := by
    calc volume cantorSet ≤ ENNReal.ofReal ((2 / 3) ^ 0) :=
          le_trans (measure_mono (fun x hx => by
            exact mem_iInter.mp hx 0)) (niv_pre_volume_le 0)
      _ = 1 := by norm_num
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (ENNReal.toReal_pos h.ne' (ne_top_of_le_ne_top (by norm_num) hle))
    (by norm_num : (2 / 3 : ℝ) < 1)
  have this : volume cantorSet ≤ ENNReal.ofReal ((2 / 3) ^ n) :=
    le_trans (measure_mono (fun x hx => mem_iInter.mp hx n)) (niv_pre_volume_le n)
  rw [ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top (by norm_num) hle) (by positivity)] at this
  linarith

/-- 仿射像保持零测。 -/
lemma niv_affine_volume (a r : ℝ) (hr : r ≠ 0) :
    volume ((fun x => a + r * x) '' cantorSet) = 0 := by
  have h : (fun x => a + r * x) '' cantorSet
      = (· + (-a)) ⁻¹' ((r⁻¹ * ·) ⁻¹' cantorSet) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      show r⁻¹ * (a + r * y + -a) ∈ cantorSet
      have : r⁻¹ * (a + r * y + -a) = y := by field_simp; ring
      rwa [this]
    · intro hx
      refine ⟨r⁻¹ * (x + -a), hx, by field_simp; ring⟩
  rw [h, measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero hr),
    niv_cantor_volume, mul_zero]

/-! ## 数字编码 -/

/-- 二进制序列的三进制 0–2 编码，落在 Cantor 集内且单射。 -/
noncomputable def niv_psi (u : ℕ → Bool) : ℝ :=
  Real.ofDigits (fun n => cond (u n) (2 : Fin 3) 0)

lemma niv_psi_mem (u : ℕ → Bool) : niv_psi u ∈ cantorSet :=
  ofDigits_bool_to_fin_three_mem_cantorSet u

lemma niv_psi_inj : Function.Injective niv_psi := by
  intro u v h
  have := ofDigits_zero_two_sequence_unique (a := fun n => cond (u n) (2 : Fin 3) 0)
    (b := fun n => cond (v n) (2 : Fin 3) 0) (by intro n; cases u n <;> decide)
    (by intro n; cases v n <;> decide) h
  funext n
  have := congrFun this n
  cases hu : u n <;> cases hv : v n <;> simp [hu, hv] at this ⊢

/-- 偶奇交织：`(u, v)` 编成一条序列，可逐坐标恢复。 -/
def niv_mix (u v : ℕ → Bool) : ℕ → Bool :=
  fun n => if Even n then u (n / 2) else v (n / 2)

lemma niv_mix_inj {u v u' v' : ℕ → Bool}
    (h : niv_mix u v = niv_mix u' v') : u = u' ∧ v = v' := by
  constructor <;> funext k
  · have := congrFun h (2 * k)
    simpa [niv_mix] using this
  · have := congrFun h (2 * k + 1)
    have hd : (2 * k + 1) / 2 = k := by omega
    simpa [niv_mix, hd] using this

/-! ## 基区间与不交仿射 Cantor 集的递归选取 -/

instance : Nonempty {p : ℚ × ℚ // p.1 < p.2} := ⟨⟨(0, 1), by norm_num⟩⟩

/-- 有理端点开区间基的枚举。 -/
noncomputable def niv_basis : ℕ → {p : ℚ × ℚ // p.1 < p.2} :=
  Classical.choose (exists_surjective_nat _)

lemma niv_basis_surj : Function.Surjective niv_basis :=
  Classical.choose_spec _

/-- 第 `i` 个基区间。 -/
noncomputable def niv_I (i : ℕ) : Set ℝ :=
  Ioo ((niv_basis i).1.1 : ℝ) ((niv_basis i).1.2 : ℝ)

/-- 参数 `p = (a, r)` 的仿射 Cantor 集。 -/
noncomputable def niv_Kp (p : ℝ × ℝ) : Set ℝ := (fun x => p.1 + p.2 * x) '' cantorSet

lemma niv_Kp_closed (p : ℝ × ℝ) : IsClosed (niv_Kp p) :=
  (isCompact_cantorSet.image (by fun_prop)).isClosed

/-- 递归步：在 `I i` 内选仿射 Cantor 集，避开此前有限个。原文用
「闭 nowhere dense 之并留下子区间」，此处用等价的测度论证：
有限并闭且零测，`I i` 去掉它仍是非空开集。 -/
lemma niv_step (i : ℕ) (L : List (ℝ × ℝ)) (hL : ∀ p ∈ L, 0 < p.2) :
    ∃ a r : ℝ, 0 < r ∧ niv_Kp (a, r) ⊆ niv_I i ∧
      Disjoint (niv_Kp (a, r)) (⋃ p ∈ {p | p ∈ L}, niv_Kp p) := by
  set F := ⋃ p ∈ {p | p ∈ L}, niv_Kp p with hF
  have hfin : {p | p ∈ L}.Finite := by
    have : {p | p ∈ L} = ↑L.toFinset := by ext p; simp
    rw [this]; exact Finset.finite_toSet _
  have hFnull : volume F = 0 := by
    rw [measure_biUnion_null_iff hfin.countable]
    intro p hp
    exact niv_affine_volume p.1 p.2 (ne_of_gt (hL p hp))
  have hFclosed : IsClosed F :=
    hfin.isClosed_biUnion (fun p _ => niv_Kp_closed p)
  have hlt : ((niv_basis i).1.1 : ℝ) < ((niv_basis i).1.2 : ℝ) := by
    exact_mod_cast (niv_basis i).2
  have hne : (niv_I i \ F).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hsub : niv_I i ⊆ F := Set.sdiff_eq_empty.mp h
    have := measure_mono (μ := volume) hsub
    rw [hFnull] at this
    simp [niv_I, Real.volume_Ioo] at this
    exact absurd this (not_le.mpr (niv_basis i).2)
  obtain ⟨x, hx⟩ := hne
  have hopen : IsOpen (niv_I i \ F) := isOpen_Ioo.sdiff hFclosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
  refine ⟨x, ε / 2, by linarith, ?_, ?_⟩
  · intro y hy
    obtain ⟨t, ht, rfl⟩ := hy
    have ht01 := cantorSet_subset_unitInterval ht
    have : x + ε / 2 * t ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [add_sub_cancel_left, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg (by linarith) ht01.1)]
      nlinarith [ht01.2, hε]
    exact (hball this).1
  · rw [Set.disjoint_left]
    intro y hy hyF
    obtain ⟨t, ht, rfl⟩ := hy
    have ht01 := cantorSet_subset_unitInterval ht
    have hmem : x + ε / 2 * t ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [add_sub_cancel_left, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg (by linarith) ht01.1)]
      nlinarith [ht01.2, hε]
    exact (hball hmem).2 hyF

/-- 递归步的选择函数。 -/
noncomputable def niv_next (i : ℕ) (L : List (ℝ × ℝ)) : ℝ × ℝ :=
  if h : ∀ p ∈ L, 0 < p.2 then
    (Classical.choose (niv_step i L h),
      Classical.choose (Classical.choose_spec (niv_step i L h)))
  else (0, 1)

lemma niv_next_spec (i : ℕ) (L : List (ℝ × ℝ)) (h : ∀ p ∈ L, 0 < p.2) :
    0 < (niv_next i L).2 ∧ niv_Kp (niv_next i L) ⊆ niv_I i ∧
      Disjoint (niv_Kp (niv_next i L)) (⋃ p ∈ {p | p ∈ L}, niv_Kp p) := by
  unfold niv_next
  rw [dite_eq_left h]
  exact Classical.choose_spec (Classical.choose_spec (niv_step i L h))

/-- 前 `n` 步选出的参数表。 -/
noncomputable def niv_seq : ℕ → List (ℝ × ℝ)
  | 0 => []
  | n + 1 => niv_seq n ++ [niv_next n (niv_seq n)]

lemma niv_seq_length (n : ℕ) : (niv_seq n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [niv_seq, ih]

/-- 第 `i` 步的参数。 -/
noncomputable def niv_par (i : ℕ) : ℝ × ℝ :=
  ((niv_seq (i + 1))[i]?).getD (0, 1)

lemma niv_par_eq_next (i : ℕ) : niv_par i = niv_next i (niv_seq i) := by
  have h : niv_seq (i + 1) = niv_seq i ++ [niv_next i (niv_seq i)] := rfl
  simp [niv_par, h, niv_seq_length]

lemma niv_mem_seq {p : ℝ × ℝ} {n : ℕ} :
    p ∈ niv_seq n ↔ ∃ i < n, niv_par i = p := by
  induction n with
  | zero => simp [niv_seq]
  | succ n ih =>
    simp only [niv_seq, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨n, by omega, niv_par_eq_next n⟩
    · rintro ⟨i, hi, rfl⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr (by rw [← h, niv_par_eq_next])

lemma niv_seq_rpos (n : ℕ) : ∀ p ∈ niv_seq n, 0 < p.2 := by
  induction n with
  | zero => intro p hp; simp [niv_seq] at hp
  | succ n ih =>
    intro p hp
    simp only [niv_seq, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact ih p hp
    · exact (niv_next_spec n (niv_seq n) ih).1

/-- 第 `i` 个仿射 Cantor 集的性质。 -/
lemma niv_par_spec (i : ℕ) :
    0 < (niv_par i).2 ∧ niv_Kp (niv_par i) ⊆ niv_I i ∧
      Disjoint (niv_Kp (niv_par i))
        (⋃ p ∈ {p | p ∈ niv_seq i}, niv_Kp p) := by
  rw [niv_par_eq_next]
  exact niv_next_spec i (niv_seq i) (niv_seq_rpos i)

/-- 各仿射 Cantor 集两两不交。 -/
lemma niv_K_disjoint {i j : ℕ} (h : i ≠ j) :
    Disjoint (niv_Kp (niv_par i)) (niv_Kp (niv_par j)) := by
  wlog hij : i < j generalizing i j
  · exact (this h.symm (by omega)).symm
  have hmem : niv_par i ∈ niv_seq j := niv_mem_seq.mpr ⟨i, hij, rfl⟩
  have hsub : niv_Kp (niv_par i) ⊆ ⋃ p ∈ {p | p ∈ niv_seq j}, niv_Kp p :=
    Set.subset_biUnion_of_mem hmem
  exact Disjoint.mono hsub le_rfl (niv_par_spec j).2.2.symm

/-! ## 编码函数 -/

lemma niv_mk_bool_arrow : #(ℕ → Bool) = 𝔠 := by
  rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]
  simp [Cardinal.two_power_aleph0]

/-- 满射 `g : 2^ω → ℝ∖{0}`（原文 Lemma 1 的 `g`）。 -/
lemma niv_g_exists : ∃ g : (ℕ → Bool) → {y : ℝ // y ≠ 0},
    Function.Surjective g := by
  have heq : #(ℕ → Bool) = #ℝ := by rw [niv_mk_bool_arrow, Cardinal.mk_real]
  obtain ⟨e⟩ := Cardinal.eq.mp heq
  refine ⟨fun u => if h : e u ≠ 0 then ⟨e u, h⟩ else ⟨1, one_ne_zero⟩, ?_⟩
  intro ⟨y, hy⟩
  obtain ⟨u, hu⟩ := e.surjective y
  exact ⟨u, by simp [hu, hy]⟩

noncomputable def niv_g : (ℕ → Bool) → {y : ℝ // y ≠ 0} :=
  Classical.choose niv_g_exists

lemma niv_g_surj : Function.Surjective niv_g := Classical.choose_spec niv_g_exists

/-- 编码点：第 `i` 个 Cantor 集内数字交织 `(u, v)` 的像。 -/
noncomputable def niv_code (i : ℕ) (u v : ℕ → Bool) : ℝ :=
  (niv_par i).1 + (niv_par i).2 * niv_psi (niv_mix u v)

lemma niv_code_mem (i : ℕ) (u v : ℕ → Bool) :
    niv_code i u v ∈ niv_Kp (niv_par i) :=
  ⟨niv_psi (niv_mix u v), niv_psi_mem _, rfl⟩

/-- 编码单射：不交性定 `i`，仿射与数字编码定 `(u, v)`。 -/
lemma niv_code_inj {i j : ℕ} {u v u' v' : ℕ → Bool}
    (h : niv_code i u v = niv_code j u' v') : i = j ∧ u = u' ∧ v = v' := by
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (niv_K_disjoint hne) (niv_code_mem i u v)
      (h ▸ niv_code_mem j u' v')
  subst hij
  have hr : (niv_par i).2 ≠ 0 := ne_of_gt (niv_par_spec i).1
  have hpsi : niv_psi (niv_mix u v) = niv_psi (niv_mix u' v') := by
    have := add_left_cancel h
    exact mul_left_cancel₀ hr this
  exact ⟨rfl, niv_mix_inj (niv_psi_inj hpsi)⟩

/-- 原文 Lemma 1（取 `Y = ℝ∖{0}`）的函数：编码点映为 `g u`，其余映为 1。 -/
noncomputable def niv_f (x : ℝ) : ℝ :=
  if h : ∃ i u v, x = niv_code i u v then
    (niv_g (Classical.choose (Classical.choose_spec h)) : ℝ)
  else 1

lemma niv_f_code (i : ℕ) (u v : ℕ → Bool) :
    niv_f (niv_code i u v) = (niv_g u : ℝ) := by
  unfold niv_f
  rw [dite_eq_left ⟨i, u, v, rfl⟩]
  obtain ⟨v₀, hx⟩ := Classical.choose_spec
    (Classical.choose_spec (⟨i, u, v, rfl⟩ :
      ∃ i' u' v', niv_code i u v = niv_code i' u' v'))
  exact congrArg (fun w => (niv_g w : ℝ)) (niv_code_inj hx).2.1.symm

lemma niv_f_ne_zero (x : ℝ) : niv_f x ≠ 0 := by
  unfold niv_f
  split
  · exact (niv_g _).2
  · norm_num

/-! ## Theorem 1 -/

/-- 原文 Theorem 1：存在 NIVP 非 Darboux 函数。 -/
theorem niv_exists : ∃ f : ℝ → ℝ, niv_Nivp f ∧ ¬ niv_Darboux f := by
  refine ⟨niv_f, ?_, ?_⟩
  · -- NIVP：目标集含非零 y，基区间内 y 的纤维含不可数零测集
    intro p q hpq _ N hNunc _ _
    obtain ⟨y, hyN, hy0⟩ : ∃ y ∈ N, y ≠ 0 := by
      by_contra h
      push Not at h
      exact hNunc (Set.Countable.mono (fun y hy => by
        simp [h y hy]) (Set.countable_singleton 0))
    obtain ⟨p', hp1, hp2⟩ := exists_rat_btwn hpq
    obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn hp2
    have hpq' : p' < q' := by exact_mod_cast hq1
    obtain ⟨i, hi⟩ := niv_basis_surj ⟨(p', q'), hpq'⟩
    have hI : niv_I i = Ioo (p' : ℝ) (q' : ℝ) := by simp [niv_I, hi]
    obtain ⟨u, hu⟩ := niv_g_surj ⟨y, hy0⟩
    have hgu : (niv_g u : ℝ) = y := congrArg Subtype.val hu
    refine ⟨niv_code i u '' univ, ?_, ?_, ?_, ?_⟩
    · intro hcount
      have hinj : Function.Injective (niv_code i u) :=
        fun v v' h => (niv_code_inj h).2.2
      obtain ⟨g, hg⟩ := Set.countable_iff_exists_injOn.mp hcount
      have hinj2 : Function.Injective (g ∘ niv_code i u) := by
        intro v v' h
        apply hinj
        apply hg (⟨v, mem_univ v, rfl⟩ : niv_code i u v ∈ niv_code i u '' univ)
          (⟨v', mem_univ v', rfl⟩ : niv_code i u v' ∈ niv_code i u '' univ)
        exact h
      have h3 : #(ℕ → Bool) ≤ ℵ₀ := by
        have := Cardinal.mk_le_of_injective hinj2
        rwa [Cardinal.mk_nat] at this
      rw [niv_mk_bool_arrow] at h3
      exact not_le.mpr Cardinal.aleph0_lt_continuum h3
    · refine measure_mono_null ?_
        (niv_affine_volume (niv_par i).1 (niv_par i).2 (ne_of_gt (niv_par_spec i).1))
      rintro x ⟨v, _, rfl⟩
      exact niv_code_mem i u v
    · intro x hx
      obtain ⟨v, _, rfl⟩ := hx
      have := (niv_par_spec i).2.1 (niv_code_mem i u v)
      rw [hI] at this
      exact ⟨lt_trans hp1 this.1, lt_trans this.2 hq2⟩
    · intro z hz
      obtain ⟨x, ⟨v, _, rfl⟩, rfl⟩ := hz
      rw [niv_f_code, hgu]
      exact hyN
  · -- 非 Darboux：取正负值而永不取 0
    intro hD
    obtain ⟨um, hum⟩ := niv_g_surj ⟨-1, by norm_num⟩
    obtain ⟨up, hup⟩ := niv_g_surj ⟨1, one_ne_zero⟩
    set xm := niv_code 0 um (fun _ => false) with hxm
    set xp := niv_code 0 up (fun _ => false) with hxp
    have hfm : niv_f xm = -1 := by
      rw [hxm, niv_f_code]; exact congrArg Subtype.val hum
    have hfp : niv_f xp = 1 := by
      rw [hxp, niv_f_code]; exact congrArg Subtype.val hup
    have hne : xm ≠ xp := by
      intro h; rw [h, hfp] at hfm; norm_num at hfm
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨x, _, hx⟩ := hD xm xp h 0 (Or.inl ⟨by rw [hfm]; norm_num,
        by rw [hfp]; norm_num⟩)
      exact niv_f_ne_zero x hx
    · obtain ⟨x, _, hx⟩ := hD xp xm h 0 (Or.inr ⟨by rw [hfm]; norm_num,
        by rw [hfp]; norm_num⟩)
      exact niv_f_ne_zero x hx

end Niv
