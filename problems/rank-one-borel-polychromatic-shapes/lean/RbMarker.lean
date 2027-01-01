/-
Borel marker 引理：自由 Borel ℤ-作用的生成元 T（或其幂）有 Borel
marker 集 M，间隔至少 N 且每点 N 步内有 marker。
原文 PaperProof.md §2 充分性段：局部有限图 x ~ T^j x（0<|j|<N）
的 Borel 极大独立集。构造：二进区间给出可数个可测独立集覆盖全空间
（rb_cand），再按编码顺序贪心选取（rb_greedyU）。
-/
import RbCore
import Mathlib.MeasureTheory.Function.Floor

namespace Rb

attribute [local instance] Classical.propDecidable

variable {X : Type*} [MeasurableSpace X] {T : Equiv.Perm X} {N : ℕ}

/-- 与 Y 中点距离在 1..N-1 步内的点集。 -/
def rb_adj (T : Equiv.Perm X) (N : ℕ) (Y : Set X) : Set X :=
  ⋃ j : ℤ, ⋃ _ : 0 < j.natAbs ∧ j.natAbs < N, (T ^ j) '' Y

theorem rb_mem_adj {Y : Set X} {y : X} {j : ℤ}
    (hy : y ∈ Y) (h0 : 0 < j.natAbs) (hN : j.natAbs < N) :
    (T ^ j) y ∈ rb_adj T N Y :=
  Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨⟨h0, hN⟩, ⟨y, hy, rfl⟩⟩⟩

/-- 迭代的逆消去。 -/
theorem rb_iter_neg_apply (j : ℤ) (x : X) : (T ^ (-j)) ((T ^ j) x) = x := by
  have h : ((T ^ (-j)) * (T ^ j)) x = x := by
    rw [← zpow_add]
    simp
  rwa [Equiv.Perm.coe_mul] at h

/-- rb_adj 可测：像集写成逆迭代的原像。 -/
theorem rb_adj_measurable (hiter : ∀ j : ℤ, Measurable ((T ^ j : Equiv.Perm X) : X → X))
    {Y : Set X} (hY : MeasurableSet Y) : MeasurableSet (rb_adj T N Y) := by
  apply MeasurableSet.iUnion; intro j
  apply MeasurableSet.iUnion; intro _
  have himg : (T ^ j) '' Y = ((T ^ (-j) : Equiv.Perm X) : X → X) ⁻¹' Y := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp [hy]
    · intro hx
      refine ⟨(T ^ (-j)) x, hx, ?_⟩
      have h := rb_iter_neg_apply (T := T) (-j) x
      simpa using h
  rw [himg]
  exact hY.preimage (hiter (-j))

/-- 二进候选独立集：f 值落在第 m 个 2⁻ᵏ 区间、且所有邻居的 f 值不在其中。
同属一个候选集的两点不能相邻。 -/
def rb_cand (f : X → ℝ) (T : Equiv.Perm X) (N k : ℕ) (m : ℤ) : Set X :=
  {x | ⌊(2 : ℝ) ^ k * f x⌋ = m ∧
    ∀ j : ℤ, 0 < j.natAbs → j.natAbs < N → ⌊(2 : ℝ) ^ k * f ((T ^ j) x)⌋ ≠ m}

theorem rb_cand_measurable {f : X → ℝ} (hf : Measurable f)
    (hiter : ∀ j : ℤ, Measurable ((T ^ j : Equiv.Perm X) : X → X)) (k : ℕ) (m : ℤ) :
    MeasurableSet (rb_cand f T N k m) := by
  have hfloor : ∀ g : X → ℝ, Measurable g →
      MeasurableSet {x | ⌊(2 : ℝ) ^ k * g x⌋ = m} ∧
      MeasurableSet {x | ⌊(2 : ℝ) ^ k * g x⌋ ≠ m} := by
    intro g hg
    have hmeas : Measurable (fun x => ⌊(2 : ℝ) ^ k * g x⌋) :=
      Int.measurable_floor.comp (measurable_const.mul hg)
    constructor
    · exact hmeas (measurableSet_singleton m)
    · exact hmeas (measurableSet_singleton m).compl
  have heq : rb_cand f T N k m =
      {x | ⌊(2 : ℝ) ^ k * f x⌋ = m} ∩
      ⋂ j : ℤ, ⋂ _ : 0 < j.natAbs ∧ j.natAbs < N,
        {x | ⌊(2 : ℝ) ^ k * f ((T ^ j) x)⌋ ≠ m} := by
    ext x
    simp only [rb_cand, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun j hj => h2 j hj.1 hj.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun j h0 hN => h2 j ⟨h0, hN⟩⟩
  rw [heq]
  apply MeasurableSet.inter (hfloor f hf).1
  apply MeasurableSet.iInter; intro j
  apply MeasurableSet.iInter; intro _
  exact (hfloor _ (hf.comp (hiter j))).2

/-- 候选集覆盖全空间：邻居有限、f 值互异，取足够细的二进区间把
f x 与所有邻居的 f 值分开。 -/
theorem rb_cand_cover {f : X → ℝ} (hfinj : Function.Injective f)
    (hfree : ∀ n : ℤ, n ≠ 0 → ∀ x, (T ^ n) x ≠ x) (x : X) :
    ∃ k : ℕ, ∃ m : ℤ, x ∈ rb_cand f T N k m := by
  -- 邻居指标的有限集
  set F : Finset ℤ := Finset.Icc (-(N : ℤ)) N with hF
  -- 每个邻居 j 需要的细度 k j：1 < 2^(k j) * |f (T^j x) - f x|
  have hchoose : ∀ j : ℤ, ∃ k : ℕ,
      j.natAbs < N → 0 < j.natAbs → 1 < (2 : ℝ) ^ k * |f ((T ^ j) x) - f x| := by
    intro j
    by_cases hj : j.natAbs < N ∧ 0 < j.natAbs
    · have hne : f ((T ^ j) x) ≠ f x := by
        intro h
        exact hfree j (fun hj0 => by simp [hj0] at hj) x (hfinj h)
      have hd : 0 < |f ((T ^ j) x) - f x| :=
        abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / |f ((T ^ j) x) - f x|)
        (show (1 : ℝ) < 2 by norm_num)
      refine ⟨k, fun _ _ => ?_⟩
      have := (div_lt_iff₀ hd).mp hk
      linarith [this]
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose kj hkj using hchoose
  -- 取统一细度 K 为各 k j 的上界
  set K := F.sup kj with hK
  refine ⟨K, ⌊(2 : ℝ) ^ K * f x⌋, rfl, ?_⟩
  intro j hj0 hjN
  have hjF : j ∈ F := by
    rw [hF]
    simp only [Finset.mem_Icc]
    constructor <;> [skip; skip] <;> omega
  have hle : kj j ≤ K := Finset.le_sup hjF
  have hbig : 1 < (2 : ℝ) ^ K * |f ((T ^ j) x) - f x| := by
    have h1 := hkj j hjN hj0
    have hmono : (2 : ℝ) ^ kj j ≤ (2 : ℝ) ^ K :=
      pow_le_pow_right₀ (by norm_num) hle
    have habs : (0 : ℝ) ≤ |f ((T ^ j) x) - f x| := abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hmono habs]
  -- 若取整相同，两数同落 [m, m+1)，差的绝对值 < 1，与 hbig 矛盾
  intro hfloor_eq
  have h1 := Int.floor_le ((2 : ℝ) ^ K * f ((T ^ j) x))
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ K * f ((T ^ j) x))
  have h3 := Int.floor_le ((2 : ℝ) ^ K * f x)
  have h4 := Int.lt_floor_add_one ((2 : ℝ) ^ K * f x)
  rw [hfloor_eq] at h1 h2
  have hdiff : |(2 : ℝ) ^ K * f ((T ^ j) x) - (2 : ℝ) ^ K * f x| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have heq : (2 : ℝ) ^ K * f ((T ^ j) x) - (2 : ℝ) ^ K * f x
      = (2 : ℝ) ^ K * (f ((T ^ j) x) - f x) := by ring
  rw [heq, abs_mul, abs_pow] at hdiff
  norm_num at hdiff
  linarith

/-- 按编码把候选集排成序列 C n，供贪心使用。 -/
def rb_candSeq (f : X → ℝ) (T : Equiv.Perm X) (N : ℕ) (n : ℕ) : Set X :=
  (Encodable.decode (α := ℕ × ℤ) n).elim ∅ (fun p => rb_cand f T N p.1 p.2)

theorem rb_candSeq_cases {f : X → ℝ} (n : ℕ) :
    rb_candSeq f T N n = ∅ ∨ ∃ k m, rb_candSeq f T N n = rb_cand f T N k m := by
  unfold rb_candSeq
  cases Encodable.decode (α := ℕ × ℤ) n with
  | none => exact Or.inl rfl
  | some p => exact Or.inr ⟨p.1, p.2, rfl⟩

theorem rb_candSeq_measurable {f : X → ℝ} (hf : Measurable f)
    (hiter : ∀ j : ℤ, Measurable ((T ^ j : Equiv.Perm X) : X → X)) (n : ℕ) :
    MeasurableSet (rb_candSeq f T N n) := by
  rcases rb_candSeq_cases (T := T) (N := N) (f := f) n with h | ⟨k, m, h⟩
  · rw [h]; exact MeasurableSet.empty
  · rw [h]; exact rb_cand_measurable hf hiter k m

theorem rb_candSeq_cover {f : X → ℝ} (hfinj : Function.Injective f)
    (hfree : ∀ n : ℤ, n ≠ 0 → ∀ x, (T ^ n) x ≠ x) (x : X) :
    ∃ n, x ∈ rb_candSeq f T N n := by
  obtain ⟨k, m, hx⟩ := rb_cand_cover (T := T) (N := N) hfinj hfree x
  refine ⟨Encodable.encode (k, m), ?_⟩
  have hdec : Encodable.decode (α := ℕ × ℤ) (Encodable.encode (k, m)) = some (k, m) :=
    Encodable.encodek _
  unfold rb_candSeq
  rw [hdec]
  exact hx

/-- 贪心已选集的累积：U (n+1) 在 U n 上加入 C n 中与已选不相邻的点。 -/
def rb_greedyU (C : ℕ → Set X) (T : Equiv.Perm X) (N : ℕ) : ℕ → Set X
  | 0 => ∅
  | n + 1 => rb_greedyU C T N n ∪ (C n \ rb_adj T N (rb_greedyU C T N n))

theorem rb_greedyU_measurable {C : ℕ → Set X}
    (hC : ∀ n, MeasurableSet (C n))
    (hiter : ∀ j : ℤ, Measurable ((T ^ j : Equiv.Perm X) : X → X)) (n : ℕ) :
    MeasurableSet (rb_greedyU C T N n) := by
  induction n with
  | zero => exact MeasurableSet.empty
  | succ n ih =>
    exact ih.union ((hC n).diff (rb_adj_measurable hiter ih))

/-- U n 恰为前 n 步选出的点之并。 -/
theorem rb_mem_greedyU {C : ℕ → Set X} {x : X} {n : ℕ} :
    x ∈ rb_greedyU C T N n ↔
    ∃ i < n, x ∈ C i \ rb_adj T N (rb_greedyU C T N i) := by
  induction n with
  | zero => simp [rb_greedyU]
  | succ n ih =>
    rw [rb_greedyU]
    simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro (h | h)
      · obtain ⟨i, hi, hxi⟩ := ih.mp h
        exact ⟨i, Nat.lt_succ_of_lt hi, hxi⟩
      · exact ⟨n, Nat.lt_succ_self n, h⟩
    · rintro ⟨i, hi, hxi⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl (ih.mpr ⟨i, hlt, hxi⟩)
      · exact Or.inr hxi

/-- Borel marker 引理：M 可测、间隔至少 N、每点 N 步内有 marker。
贪心极大独立集：M 为各步选出点之并；分离性由候选集独立性与贪心
排除相邻点，syndetic 由极大性（覆盖的候选步上未被选则与已选相邻）。 -/
theorem rb_marker (A : Action X) (T' : Equiv.Perm X)
    (hT : Measurable (T' : X → X)) (hTinv : Measurable (T'.symm : X → X))
    (hfree : ∀ n : ℤ, n ≠ 0 → ∀ x, (T' ^ n) x ≠ x) (N' : ℕ) (hN : 0 < N') :
    ∃ M : Set X, MeasurableSet M ∧
      (∀ x ∈ M, ∀ j : ℤ, j ≠ 0 → (T' ^ j) x ∈ M → N' ≤ j.natAbs) ∧
      (∀ x, ∃ j : ℤ, j.natAbs < N' ∧ (T' ^ j) x ∈ M) := by
  -- T' 的迭代可测：把 T' 装成 Action 复用 RbCore.measurable_iter
  let B : Action X := ⟨T', hT, hTinv, hfree, A.f, A.measurable_f, A.injective_f⟩
  have hiter : ∀ j : ℤ, Measurable ((T' ^ j : Equiv.Perm X) : X → X) :=
    fun j => B.measurable_iter j
  have hCmeas : ∀ n, MeasurableSet (rb_candSeq A.f T' N' n) :=
    fun n => rb_candSeq_measurable A.measurable_f hiter n
  have hUmeas : ∀ n, MeasurableSet (rb_greedyU (rb_candSeq A.f T' N') T' N' n) :=
    fun n => rb_greedyU_measurable hCmeas hiter n
  refine ⟨⋃ n, rb_candSeq A.f T' N' n \
      rb_adj T' N' (rb_greedyU (rb_candSeq A.f T' N') T' N' n), ?_, ?_, ?_⟩
  · -- 可测：可数并
    exact MeasurableSet.iUnion fun n =>
      (hCmeas n).diff (rb_adj_measurable hiter (hUmeas n))
  · -- 分离性
    intro x hxM j hj0 hjM
    by_contra hlt
    push Not at hlt
    have hj0' : 0 < j.natAbs := Int.natAbs_pos.mpr hj0
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxM
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hjM
    rcases lt_trichotomy i l with h | h | h
    · -- x 先选，则后选的 (T'^j) x 应被排除
      exact hl.2 (rb_mem_adj (rb_mem_greedyU.mpr ⟨i, h, hi⟩) hj0' hlt)
    · -- 同一步选出：同属一个候选独立集，不可能相邻
      subst h
      rcases rb_candSeq_cases (f := A.f) (T := T') (N := N') i with hempty | ⟨k, m, heq⟩
      · rw [hempty] at hi
        simp at hi
      · rw [heq] at hi hl
        exact hi.1.2 j hj0' hlt hl.1.1
    · -- (T'^j) x 先选，则后选的 x 应被排除
      have hxadj : x ∈ rb_adj T' N' (rb_greedyU (rb_candSeq A.f T' N') T' N' i) := by
        have hmem := rb_mem_adj (T := T') (N := N') (j := -j)
          (rb_mem_greedyU.mpr ⟨l, h, hl⟩) (by simpa using hj0') (by simpa using hlt)
        rwa [rb_iter_neg_apply] at hmem
      exact hi.2 hxadj
  · -- syndetic：极大性
    intro x
    obtain ⟨n, hn⟩ := rb_candSeq_cover (T := T') (N := N') A.injective_f hfree x
    by_cases hadj : x ∈ rb_adj T' N' (rb_greedyU (rb_candSeq A.f T' N') T' N' n)
    · -- x 与已选点 y 相邻，y 即 N' 步内的 marker
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hadj
      obtain ⟨⟨hj0, hjN⟩, y, hyU, hyx⟩ := Set.mem_iUnion.mp hj
      obtain ⟨i, -, hyi⟩ := rb_mem_greedyU.mp hyU
      refine ⟨-j, by simpa using hjN, ?_⟩
      have hyM : y ∈ ⋃ n, rb_candSeq A.f T' N' n \
          rb_adj T' N' (rb_greedyU (rb_candSeq A.f T' N') T' N' n) :=
        Set.mem_iUnion.mpr ⟨i, hyi⟩
      have hxy : (T' ^ (-j)) x = y := by
        rw [← hyx]
        exact rb_iter_neg_apply j y
      rw [hxy]
      exact hyM
    · -- x 未被排除，在第 n 步被选
      refine ⟨0, by simpa using hN, ?_⟩
      simpa using (Set.mem_iUnion.mpr ⟨n, hn, hadj⟩ :
        x ∈ ⋃ n, rb_candSeq A.f T' N' n \
          rb_adj T' N' (rb_greedyU (rb_candSeq A.f T' N') T' N' n))

end Rb
