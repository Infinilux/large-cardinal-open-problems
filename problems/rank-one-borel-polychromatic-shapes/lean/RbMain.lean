/-
§2 组装 + §3 普适阈值 + 等差数列阈值。
原文：problems/rank-one-borel-polychromatic-shapes/PaperProof.md §2–§3。
共线形状 ℤ^d 版未做（普适障碍需 ℤ^d 见证作用）。
注：RbSufficiency 的单片同态定理原名 rb_piece 与 RbNecessity 的
rb_piece 定义重名、无法同时 import，已改名 rb_piece_hom。
-/
import RbNecessity
import RbSufficiency
import RbBaire

namespace Rb

open RankOnePolychromatic

attribute [local instance] Classical.propDecidable

/-- §2 一般有限有向图判据：必要性需 X 非空，充分性不需。 -/
theorem rb_criterion : CriterionStatement := by
  intro X V _ _ _ _ A E
  exact ⟨fun ⟨h, hh⟩ => rb_necessity A E h hh, rb_sufficiency A E⟩

variable {T : Finset ℤ} {L k : ℕ}

/-- 染色 ↔ 同态（作用版）：窗口 h(x)(i)=c(S^i x)；
反向取首字母，多色性借 §1 路径论证（轨道即双无穷路径）。 -/
theorem rb_coloring_iff_hom {X : Type*} [MeasurableSpace X] (A : Action X)
    (hT : ShapeHyp T L) :
    (∃ c, PolyColoring A T k c) ↔ ∃ h, Hom A (Edge T L k) h := by
  constructor
  · rintro ⟨c, hcmeas, hccol⟩
    refine ⟨fun x i => c ((A.S ^ (i.val : ℤ)) x), ?_, ?_⟩
    · intro v
      have heq : (fun x i => c ((A.S ^ (i.val : ℤ)) x)) ⁻¹' {v}
          = ⋂ i : Fin L, (A.S ^ (i.val : ℤ)) ⁻¹' (c ⁻¹' {v i}) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
        exact funext_iff
      rw [heq]
      exact MeasurableSet.iInter fun i => A.measurable_iter _ (hcmeas (v i))
    · intro x
      refine ⟨fun j => c ((A.S ^ (j.val : ℤ)) x), fun _ => rfl, ?_, ?_⟩
      · intro i
        show c ((A.S ^ ((i.val + 1 : ℕ) : ℤ)) x) = c ((A.S ^ (i.val : ℤ)) (A.S x))
        have e : ((i.val + 1 : ℕ) : ℤ) = (i.val : ℤ) + 1 := by push_cast; ring
        rw [e, A.iter_add, A.iter_one]
      · intro col
        obtain ⟨t, htT, ht⟩ := hccol x col
        refine ⟨t, htT, by
          have h1 := hT.le_max t htT
          have h2 := hT.nonneg t htT
          omega, ?_⟩
        show c ((A.S ^ (t.toNat : ℤ)) x) = col
        rwa [Int.toNat_of_nonneg (hT.nonneg t htT)]
  · rintro ⟨h, hmeas, hedge⟩
    refine ⟨fun x => h x ⟨0, hT.one_le⟩, ?_, ?_⟩
    · intro col
      have heq : (fun x => h x ⟨0, hT.one_le⟩) ⁻¹' {col}
          = ⋃ v : {v : Word L k // v ⟨0, hT.one_le⟩ = col}, h ⁻¹' {v.val} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
        exact ⟨fun hx => ⟨⟨h x, hx⟩, rfl⟩, fun ⟨⟨v, hv⟩, hxv⟩ => hxv ▸ hv⟩
      rw [heq]
      exact MeasurableSet.iUnion fun v => hmeas v.val
    · intro x col
      have hpath : IsPath T L k (fun n => h ((A.S ^ n) x)) := by
        intro n
        have e : (A.S ^ (n + 1)) x = A.S ((A.S ^ n) x) := by
          rw [show n + 1 = 1 + n by ring, A.iter_add, A.iter_one]
        show Edge T L k (h ((A.S ^ n) x)) (h ((A.S ^ (n + 1)) x))
        rw [e]
        exact hedge _
      obtain ⟨t, htT, ht⟩ := isPolychromatic_firstLetter hT hpath 0 col
      exact ⟨t, htT, by simpa using ht⟩

/-- 固定作用判据：染色存在 ⟺ 按周期分划。
P 空时分划覆盖与 X 非空矛盾，故无染色，与判据一致。 -/
theorem rb_fixed_criterion {X : Type*} [MeasurableSpace X] [Nonempty X]
    (A : Action X) (hT : ShapeHyp T L) :
    (∃ c, PolyColoring A T k c) ↔ PeriodPartition A (Edge T L k) :=
  (rb_coloring_iff_hom A hT).trans (rb_criterion A (Edge T L k))

/-- k 被一切（非空）自由 Borel ℤ-作用容许。 -/
def rb_admissible (T : Finset ℤ) (k : ℕ) : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] [Nonempty X] (A : Action X),
    ∃ c, PolyColoring A T k c

/-- 见证作用的底层空间非空：单点支撑序列无周期。 -/
instance rb_witness_nonempty : Nonempty rb_freeSet :=
  ⟨⟨fun n => decide (n = 0), fun n hn hcon => by
    have h0 := congrFun hcon 0
    simp [hn] at h0⟩⟩

/-- 空集对任意 p 是 p-循环的（相位取常值 0）。 -/
theorem rb_pcyclic_empty {X : Type*} [MeasurableSpace X] (A : Action X)
    (p : ℕ) : PCyclic A p ∅ := by
  refine ⟨fun x => by simp, MeasurableSet.empty, fun _ => 0, fun r => ?_,
    fun x hx => absurd hx (Set.notMem_empty x)⟩
  by_cases hr : r = 0
  · have : (fun _ : X => (0 : ZMod p)) ⁻¹' {r} = Set.univ := by
      ext x; simp [hr]
    rw [this]; exact MeasurableSet.univ
  · have : (fun _ : X => (0 : ZMod p)) ⁻¹' {r} = ∅ := by
      ext x; simp [eq_comm, hr]
    rw [this]; exact MeasurableSet.empty

/-- 全空间 1-循环：ZMod 1 相位恒 0。 -/
theorem rb_pcyclic_univ_one {X : Type*} [MeasurableSpace X] (A : Action X) :
    PCyclic A 1 Set.univ := by
  refine ⟨fun x => by simp, MeasurableSet.univ, fun _ => 0, fun r => ?_,
    fun x _ => Subsingleton.elim _ _⟩
  have : (fun _ : X => (0 : ZMod 1)) ⁻¹' {r} = Set.univ := by
    ext x; simp [Subsingleton.elim r 0]
  rw [this]; exact MeasurableSet.univ

/-- 普适判据：k 被一切作用容许 ⟺ 1 ∈ P(T,k)。
正向用见证作用；反向单片 X 本身 1-循环、余片取空。 -/
theorem rb_universal_criterion (hT : ShapeHyp T L) :
    rb_admissible.{0} T k ↔ 1 ∈ periods (Edge T L k) := by
  constructor
  · intro hadm
    obtain ⟨c, hc⟩ := hadm (X := ↥rb_freeSet) rb_witnessAction
    obtain ⟨h, hh⟩ := (rb_coloring_iff_hom rb_witnessAction hT).mp ⟨c, hc⟩
    exact rb_witness_period_one _ (rb_necessity rb_witnessAction _ h hh)
  · intro h1 X _ _ A
    have hpart : PeriodPartition A (Edge T L k) := by
      refine ⟨fun p => if p = 1 then Set.univ else ∅, ?_, ?_, ?_⟩
      · intro p _
        by_cases hp : p = 1
        · subst hp; simpa using rb_pcyclic_univ_one A
        · simpa [hp] using rb_pcyclic_empty A p
      · intro p q _ _ hpq
        by_cases hp : p = 1 <;> by_cases hq : q = 1
        · exact absurd (hp.trans hq.symm) hpq
        · simp [hp, hq]
        · simp [hp, hq]
        · simp [hp, hq]
      · intro x
        exact ⟨1, h1, by simp⟩
    obtain ⟨h, hh⟩ := rb_sufficiency A _ hpart
    exact (rb_coloring_iff_hom A hT).mpr ⟨h, hh⟩

/-- k=1 时 1 ∈ P(T,1)：单顶点词图有自环，周期 1。 -/
theorem rb_one_mem_periods_one (hT : ShapeHyp T L) :
    1 ∈ periods (Edge T L 1) := by
  have hedge : Edge T L 1 (fun _ => 0) (fun _ => 0) :=
    ⟨fun _ => 0, fun _ => rfl, fun _ => rfl,
      fun col => ⟨0, hT.zero_mem, by simp, Subsingleton.elim _ _⟩⟩
  have hcyc : Cyclic (Edge T L 1) (fun _ => 0) :=
    ⟨1, one_pos, Walk.single hedge⟩
  have hper : periodAt (Edge T L 1) (fun _ => 0) = 1 :=
    Nat.dvd_one.mp (periodAt_dvd_return (Walk.single hedge))
  exact Finset.mem_image.mpr ⟨fun _ => 0,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcyc⟩, hper⟩

/-- 被一切作用容许的 k 不超过 |T|：见证作用上每色选一个出现位置，
位置互不相同（同位置同色），故 Fin k 单射入 T。 -/
theorem rb_admissible_le_card (hadm : rb_admissible.{0} T k) :
    k ≤ T.card := by
  obtain ⟨c, -, hccol⟩ := hadm (X := ↥rb_freeSet) rb_witnessAction
  obtain ⟨x₀⟩ := (inferInstance : Nonempty ↥rb_freeSet)
  choose t htT ht using fun col => hccol x₀ col
  have hinj : Function.Injective (fun col => (⟨t col, htT col⟩ : {t // t ∈ T})) := by
    intro a b hab
    have htab : t a = t b := congrArg Subtype.val hab
    calc a = c ((rb_witnessAction.S ^ t a) x₀) := (ht a).symm
      _ = c ((rb_witnessAction.S ^ t b) x₀) := by rw [htab]
      _ = b := ht b
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa using hcard

/-- b(T) 公式：bThreshold 是被一切作用容许的最大 k。
本身容许：1 ∈ P(T,1) 且 1 ≤ |T|，findGreatest_spec 给 1 ∈ P(T,b(T))；
最大性：容许的 k ≤ |T| 且 1 ∈ P(T,k)，findGreatest 最大性。 -/
theorem rb_bThreshold_isGreatest (hT : ShapeHyp T L) :
    IsGreatest {k | rb_admissible.{0} T k} (bThreshold T L) := by
  have hcardpos : 0 < T.card := Finset.card_pos.mpr ⟨0, hT.zero_mem⟩
  constructor
  · show rb_admissible.{0} T (bThreshold T L)
    rw [rb_universal_criterion hT]
    exact Nat.findGreatest_spec (P := fun k => 1 ∈ periods (Edge T L k)) hcardpos (rb_one_mem_periods_one hT)
  · intro k hk
    exact Nat.le_findGreatest (P := fun k => 1 ∈ periods (Edge T L k)) (rb_admissible_le_card hk)
      ((rb_universal_criterion hT).mp hk)

/-- b(T) 本身被一切作用容许。 -/
theorem rb_bThreshold_admissible (hT : ShapeHyp T L) :
    rb_admissible.{0} T (bThreshold T L) :=
  (rb_bThreshold_isGreatest hT).1

/-- 任何被一切作用容许的 k ≤ b(T)。 -/
theorem rb_le_bThreshold (hT : ShapeHyp T L) {k : ℕ}
    (hk : rb_admissible.{0} T k) : k ≤ bThreshold T L :=
  (rb_bThreshold_isGreatest hT).2 hk

/-- 双无穷路径上定长步行。 -/
theorem rb_walk_path {v : ℤ → Word L k} (hv : IsPath T L k v) (m : ℤ) :
    ∀ n : ℕ, Walk (Edge T L k) n (v m) (v (m + n)) := by
  intro n
  induction n with
  | zero => simpa using Walk.nil (v m)
  | succ n ih =>
    have h := ih.append (Walk.single (hv (m + n)))
    have e : m + ((n + 1 : ℕ) : ℤ) = m + (n : ℤ) + 1 := by push_cast; ring
    rw [e]
    exact h

/-- 普通（非 Borel）多色数：ℤ 上多色染色存在 ⟺ P(T,k) 非空。
正向路径重复顶点给闭步行；反向圈上返回步行周期延拓为路径。 -/
theorem rb_ordinary_iff (hT : ShapeHyp T L) :
    (∃ c : ℤ → Fin k, IsPolychromatic T k c) ↔
      (periods (Edge T L k)).Nonempty := by
  constructor
  · intro hc
    obtain ⟨v, hv⟩ := (exists_coloring_iff_exists_path hT).mp hc
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card (Word L k) + 1) => v i.val) (by simp)
    wlog hlt : i.val < j.val generalizing i j with H
    · exact H j i (Ne.symm hij) hfeq.symm
        (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun hle => hij (Fin.ext hle.symm)))
    have hw := rb_walk_path hv i.val (j.val - i.val)
    have e : (i.val : ℤ) + ((j.val - i.val : ℕ) : ℤ) = (j.val : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hlt)]; ring
    rw [e, ← hfeq] at hw
    exact ⟨periodAt _ (v i.val), Finset.mem_image.mpr ⟨v i.val,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨j.val - i.val, by omega, hw⟩⟩, rfl⟩⟩
  · rintro ⟨p, hp⟩
    simp only [periods, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    obtain ⟨v, hv, -⟩ := hp
    obtain ⟨n, hn, hwalk⟩ := hv
    obtain ⟨seq, h0, hnn, hedge⟩ := rb_walk_seq hwalk
    haveI : NeZero n := ⟨hn.ne'⟩
    refine (exists_coloring_iff_exists_path hT).mpr
      ⟨fun m => seq ((m : ZMod n).val), ?_⟩
    intro m
    set r := (m : ZMod n).val with hr
    have hrlt : r < n := ZMod.val_lt _
    have hsucc : (((m + 1 : ℤ) : ZMod n)).val = (r + 1) % n := by
      have e : ((m + 1 : ℤ) : ZMod n) = ((r + 1 : ℕ) : ZMod n) := by
        push_cast
        have hcast : ((r : ℕ) : ZMod n) = (m : ZMod n) := by simp [hr]
        rw [hcast]
      rw [e, ZMod.val_natCast]
    show Edge T L k (seq r) (seq (((m + 1 : ℤ) : ZMod n).val))
    by_cases hcase : r + 1 < n
    · rw [hsucc, Nat.mod_eq_of_lt hcase]
      exact hedge r hrlt
    · have hr1 : r + 1 = n := by omega
      rw [hsucc, hr1, Nat.mod_self]
      have hseq : seq (r + 1) = seq 0 := by rw [hr1, hnn, h0]
      have h := hedge r hrlt
      rwa [hseq] at h

/-! ## 等差形状 T = {0, …, q-1}，L = q-1，b(T) = q-1 -/

/-- 模 m 平移可命中任一剩余类。 -/
theorem rb_exists_add_mod_eq {m s i : ℕ} (hm : 0 < m) (hs : s < m) :
    ∃ p < m, (i + p) % m = s := by
  refine ⟨(s + m - i % m) % m, Nat.mod_lt _ hm, ?_⟩
  have hi : i % m < m := Nat.mod_lt _ hm
  have hcong : i + (s + m - i % m) % m ≡ s + m [MOD m] := by
    have h1 := Nat.ModEq.add (Nat.mod_modEq i m).symm
      (Nat.mod_modEq (s + m - i % m) m)
    have heq : i % m + (s + m - i % m) = s + m := by omega
    rwa [heq] at h1
  unfold Nat.ModEq at hcong
  rwa [Nat.add_mod_right, Nat.mod_eq_of_lt hs] at hcong

/-- 等差形状满足形状假设且 |T| = q。 -/
theorem rb_arith_shapeHyp {q : ℕ} (hq : 2 ≤ q) :
    ShapeHyp (Finset.Icc 0 ((q : ℤ) - 1)) (q - 1) := by
  have hcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  refine ⟨Finset.mem_Icc.mpr ⟨le_refl 0, by omega⟩,
    fun t ht => (Finset.mem_Icc.mp ht).1,
    Finset.mem_Icc.mpr ⟨by rw [hcast]; omega, by rw [hcast]⟩,
    fun t ht => by
      have h := (Finset.mem_Icc.mp ht).2
      rw [hcast]; exact h,
    by omega⟩

theorem rb_arith_card {q : ℕ} (_hq : 2 ≤ q) :
    (Finset.Icc 0 ((q : ℤ) - 1)).card = q := by
  rw [Int.card_Icc]
  simp

/-- 字母序列的窗口是等差形状词图的边（每 q 个连续字母见全部颜色时）。 -/
theorem rb_arith_edge_window {q k : ℕ} (hq : 2 ≤ q) (a : ℕ → Fin k)
    (hcol : ∀ i, ∀ col : Fin k, ∃ p < q, a (i + p) = col) (i : ℕ) :
    Edge (Finset.Icc 0 ((q : ℤ) - 1)) (q - 1) k
      (fun j => a (i + j.val)) (fun j => a (i + 1 + j.val)) := by
  refine ⟨fun j => a (i + j.val), fun _ => rfl, ?_, ?_⟩
  · intro j
    show a (i + (j.val + 1)) = a (i + 1 + j.val)
    congr 1
    omega
  · intro col
    obtain ⟨p, hp, hap⟩ := hcol i col
    refine ⟨(p : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      by rw [Int.toNat_natCast]; omega, ?_⟩
    show a (i + (p : ℤ).toNat) = col
    rw [Int.toNat_natCast]
    exact hap

/-- 顶点序列逐步有边则给出步行。 -/
theorem rb_walk_window {V : Type*} {E : V → V → Prop} (seq : ℕ → V)
    (hedge : ∀ i, E (seq i) (seq (i + 1))) :
    ∀ n, Walk E n (seq 0) (seq n) := by
  intro n
  induction n with
  | zero => exact Walk.nil _
  | succ n ih => exact ih.append (Walk.single (hedge n))

/-- 1 ∈ P(T,q-1)：周期词 0..q-2 给长度 q-1 返回，
词 0..q-2,q-2 周期延拓给长度 q 返回，gcd=1。 -/
theorem rb_arith_one_mem {q : ℕ} (hq : 2 ≤ q) :
    1 ∈ periods (Edge (Finset.Icc 0 ((q : ℤ) - 1)) (q - 1) (q - 1)) := by
  -- 顶点 v = 0,1,…,q-2
  set v : Word (q - 1) (q - 1) := fun j => ⟨j.val, j.isLt⟩ with hv
  -- 字母序列 a：周期 q-1 的 0..q-2
  set a : ℕ → Fin (q - 1) := fun i => ⟨i % (q - 1), Nat.mod_lt _ (by omega)⟩ with ha
  have ha_col : ∀ i, ∀ col : Fin (q - 1), ∃ p < q, a (i + p) = col := by
    intro i col
    obtain ⟨p, hp, hpm⟩ := rb_exists_add_mod_eq (m := q - 1) (s := col.val)
      (i := i) (by omega) col.isLt
    exact ⟨p, by omega, Fin.ext hpm⟩
  have hw1 : Walk (Edge (Finset.Icc 0 ((q : ℤ) - 1)) (q - 1) (q - 1))
      (q - 1) v v := by
    have h := rb_walk_window (fun i (j : Fin (q - 1)) => a (i + j.val))
      (fun i => rb_arith_edge_window hq a ha_col i) (q - 1)
    have e0 : (fun j => a (0 + j.val)) = v := by
      funext j
      apply Fin.ext
      show (0 + j.val) % (q - 1) = j.val
      rw [Nat.zero_add, Nat.mod_eq_of_lt j.isLt]
    have en : (fun j => a (q - 1 + j.val)) = v := by
      funext j
      apply Fin.ext
      show (q - 1 + j.val) % (q - 1) = j.val
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
    rwa [e0, en] at h
  -- 字母序列 b：周期 q 的 0..q-2,q-2
  set b : ℕ → Fin (q - 1) := fun i =>
    ⟨min (i % q) (q - 2), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩ with hb
  have hb_col : ∀ i, ∀ col : Fin (q - 1), ∃ p < q, b (i + p) = col := by
    intro i col
    obtain ⟨p, hp, hpm⟩ := rb_exists_add_mod_eq (m := q) (s := col.val)
      (i := i) (by omega) (by have := col.isLt; omega)
    refine ⟨p, hp, Fin.ext ?_⟩
    show min ((i + p) % q) (q - 2) = col.val
    rw [hpm, min_eq_left (by have := col.isLt; omega)]
  have hwq : Walk (Edge (Finset.Icc 0 ((q : ℤ) - 1)) (q - 1) (q - 1))
      q v v := by
    have h := rb_walk_window (fun i (j : Fin (q - 1)) => b (i + j.val))
      (fun i => rb_arith_edge_window hq b hb_col i) q
    have e0 : (fun j => b (0 + j.val)) = v := by
      funext j
      apply Fin.ext
      show min ((0 + j.val) % q) (q - 2) = j.val
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by have := j.isLt; omega),
        min_eq_left (by have := j.isLt; omega)]
    have en : (fun j => b (q + j.val)) = v := by
      funext j
      apply Fin.ext
      show min ((q + j.val) % q) (q - 2) = j.val
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := j.isLt; omega),
        min_eq_left (by have := j.isLt; omega)]
    rwa [e0, en] at h
  have hcyc : Cyclic (Edge (Finset.Icc 0 ((q : ℤ) - 1)) (q - 1) (q - 1)) v :=
    ⟨q - 1, by omega, hw1⟩
  have hper : periodAt (Edge (Finset.Icc 0 ((q : ℤ) - 1)) (q - 1) (q - 1)) v
      = 1 := by
    have hd1 := periodAt_dvd_return hw1
    have hdq := periodAt_dvd_return hwq
    have hd := Nat.dvd_sub hdq hd1
    rw [show q - (q - 1) = 1 by omega] at hd
    exact Nat.dvd_one.mp hd
  exact Finset.mem_image.mpr ⟨v,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcyc⟩, hper⟩

/-- 1 ∉ P(T,q) 的核心：k=q 时任一闭步行长度被 q 整除。
窗口长 q 全彩虹 ⇒ 扩展词单射、顶点字母两两不同；
字母序列 a_i（第 i 个顶点的首字母）满足 a_{i+q}=a_i，
闭步行给出 a_n=a_0，再由 a_0,…,a_{q-1} 两两不同得 q∣n。 -/
theorem rb_arith_dvd_of_closed {q : ℕ} (hq : 2 ≤ q)
    {v : Word (q - 1) q} {n : ℕ}
    (hw : Walk (Edge (Finset.Icc 0 ((q : ℤ) - 1)) (q - 1) q) n v v) :
    q ∣ n := by
  obtain ⟨seq, h0, hnn, hedge⟩ := rb_walk_seq hw
  set a : ℕ → Fin q := fun i => seq i ⟨0, by omega⟩ with ha_def
  -- 每条边的扩展词单射（长 q、见全部 q 色 ⇒ 双射）
  have hedge_inj : ∀ i, i < n → ∃ w : Fin (q - 1 + 1) → Fin q,
      (∀ j, w j.castSucc = seq i j) ∧ (∀ j, w j.succ = seq (i + 1) j) ∧
        Function.Injective w := by
    intro i hi
    obtain ⟨w, hwa, hwb, hcol⟩ := hedge i hi
    have hsurj : Function.Surjective w := by
      intro col
      obtain ⟨t, -, htlt, ht⟩ := hcol col
      exact ⟨⟨t.toNat, htlt⟩, ht⟩
    exact ⟨w, hwa, hwb, (Finite.injective_iff_surjective_of_equiv (finCongr (by omega : q - 1 + 1 = q))).mpr hsurj⟩
  -- 顶点字母两两不同
  have hseq_inj : ∀ i, i < n → Function.Injective (seq i) := by
    intro i hi
    obtain ⟨w, hwa, -, hwinj⟩ := hedge_inj i hi
    intro x y hxy
    have h := hwinj (show w x.castSucc = w y.castSucc by rw [hwa, hwa]; exact hxy)
    have hval : x.val = y.val := congrArg (fun z : Fin (q - 1 + 1) => z.val) h
    exact Fin.ext hval
  -- 重叠：seq i 的第 j+1 字母 = seq (i+1) 的第 j 字母
  have hoverlap : ∀ i, i < n → ∀ j : Fin (q - 1), ∀ hj : j.val + 1 < q - 1,
      seq i ⟨j.val + 1, hj⟩ = seq (i + 1) j := by
    intro i hi j hj
    obtain ⟨w, hwa, hwb, -⟩ := hedge i hi
    rw [← hwa ⟨j.val + 1, hj⟩, ← hwb j]
    congr 1
  -- 字母传播：seq i 第 j 字母 = a_{i+j}
  have hletter : ∀ i j, ∀ hj : j < q - 1, i + j ≤ n →
      seq i ⟨j, hj⟩ = a (i + j) := by
    intro i j
    induction j generalizing i with
    | zero =>
      intro _ _
      show seq i ⟨0, by omega⟩ = a (i + 0)
      simp [ha_def]
    | succ j ih =>
      intro hj hij
      calc seq i ⟨j + 1, hj⟩ = seq (i + 1) ⟨j, by omega⟩ :=
            hoverlap i (by omega) ⟨j, by omega⟩ hj
        _ = a (i + 1 + j) := ih (i + 1) (by omega) (by omega)
        _ = a (i + (j + 1)) := by congr 1; omega
  -- a_{i+q-1} 不在 seq i 的字母中（扩展词单射，末字母不同于前 q-1 个）
  have hlast : ∀ i, i + q - 1 ≤ n →
      a (i + q - 1) ∉ Finset.univ.image (seq i) := by
    intro i hi hmem
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
    obtain ⟨w, hwa, hwb, hwinj⟩ := hedge_inj i (by omega)
    have e1 : a (i + q - 1) = w ⟨q - 1, by omega⟩ := by
      have h1 := hletter (i + 1) (q - 2) (by omega) (by omega)
      rw [show i + 1 + (q - 2) = i + q - 1 by omega] at h1
      have h2 := hwb ⟨q - 2, by omega⟩
      rw [← h1, ← h2]
      congr 1
      apply Fin.ext
      simp
      omega
    have h3 : w j.castSucc = w ⟨q - 1, by omega⟩ := by
      rw [hwa, hj, e1]
    have h4 := congrArg Fin.val (hwinj h3)
    simp at h4
    have := j.isLt
    omega
  -- 补集单点：seq i 字母外的两色必相等
  have hcompl : ∀ i, i < n → ∀ x y : Fin q,
      x ∉ Finset.univ.image (seq i) → y ∉ Finset.univ.image (seq i) →
      x = y := by
    intro i hi x y hx hy
    have hcard : (Finset.univ \ Finset.univ.image (seq i)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_image_of_injective _ (hseq_inj i hi),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    have hx' : x ∈ Finset.univ \ Finset.univ.image (seq i) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    have hy' : y ∈ Finset.univ \ Finset.univ.image (seq i) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
    rw [hz] at hx' hy'
    simp at hx' hy'
    rw [hx', hy']
  -- 字母序列 q-周期
  have hper : ∀ i, i + q ≤ n → a (i + q) = a i := by
    intro i hi
    apply hcompl (i + 1) (by omega)
    · have h := hlast (i + 1) (by omega)
      rwa [show i + 1 + q - 1 = i + q by omega] at h
    · intro hmem
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
      rw [hletter (i + 1) j.val j.isLt (by have := j.isLt; omega)] at hj
      by_cases hj2 : j.val + 1 < q - 1
      · have e1 : a (i + 1 + j.val) = seq i ⟨j.val + 1, hj2⟩ := by
          have h := hletter i (j.val + 1) hj2 (by have := j.isLt; omega)
          rw [show i + (j.val + 1) = i + 1 + j.val by omega] at h
          exact h.symm
        have e2 : a i = seq i ⟨0, by omega⟩ := by
          have h := hletter i 0 (by omega) (by omega)
          simpa using h.symm
        have hinj := hseq_inj i (by omega)
          (show seq i ⟨j.val + 1, hj2⟩ = seq i ⟨0, by omega⟩ by
            rw [← e1, ← e2]; exact hj)
        have hval := congrArg Fin.val hinj
        simp at hval
      · have hj3 : j.val = q - 2 := by have := j.isLt; omega
        apply hlast i (by omega)
        rw [show i + q - 1 = i + 1 + j.val by omega, hj]
        exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by
          have h := hletter i 0 (by omega) (by omega)
          simpa using h⟩
  -- 收尾：a_n = a_0 与 q-周期、首 q 个字母两两不同 ⇒ q ∣ n
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · rw [hn0]; exact dvd_zero q
  · have han : a n = a 0 := by
      show seq n ⟨0, by omega⟩ = seq 0 ⟨0, by omega⟩
      rw [hnn, h0]
    have hper_iter : ∀ t, n % q + q * t ≤ n → a (n % q + q * t) = a (n % q) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have hle : q * t ≤ q * (t + 1) :=
          Nat.mul_le_mul_left q (Nat.le_succ t)
        have step : a ((n % q + q * t) + q) = a (n % q + q * t) :=
          hper _ (by
            have he : q * (t + 1) = q * t + q := by ring
            omega)
        rw [show n % q + q * (t + 1) = (n % q + q * t) + q by ring, step,
          ih (by omega)]
    have har : a (n % q) = a 0 := by
      have h1 := hper_iter (n / q) (by rw [Nat.mod_add_div])
      rw [Nat.mod_add_div, han] at h1
      exact h1.symm
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hr
    have hrlt : n % q < q := Nat.mod_lt _ (by omega)
    have hrle : n % q ≤ n := Nat.mod_le _ _
    by_cases hcase : n % q < q - 1
    · have e1 : a (n % q) = seq 0 ⟨n % q, hcase⟩ := by
        have h := hletter 0 (n % q) hcase (by omega)
        simpa using h.symm
      have e2 : a 0 = seq 0 ⟨0, by omega⟩ := by
        have h := hletter 0 0 (by omega) (by omega)
        simpa using h.symm
      have hinj := hseq_inj 0 hnpos
        (show seq 0 ⟨n % q, hcase⟩ = seq 0 ⟨0, by omega⟩ by
          rw [← e1, ← e2]; exact har)
      have hval := congrArg Fin.val hinj
      simp at hval
      exact hr hval
    · have hrq : n % q = q - 1 := by omega
      apply hlast 0 (by omega)
      rw [show 0 + q - 1 = n % q by omega, har]
      exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by
        have h := hletter 0 0 (by omega) (by omega)
        simpa using h⟩

/-- 1 ∉ P(T,q)：圈上顶点周期被 q 整除，q ≥ 2 故 ≠ 1。 -/
theorem rb_arith_one_not_mem {q : ℕ} (hq : 2 ≤ q) :
    1 ∉ periods (Edge (Finset.Icc 0 ((q : ℤ) - 1)) (q - 1) q) := by
  intro h1
  simp only [periods, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at h1
  obtain ⟨v, hv, hper⟩ := h1
  have hdvd : q ∣ periodAt (Edge (Finset.Icc 0 ((q : ℤ) - 1)) (q - 1) q) v :=
    dvd_periodAt hv (fun n hw => rb_arith_dvd_of_closed hq hw)
  rw [hper] at hdvd
  have := Nat.le_of_dvd one_pos hdvd
  omega

/-- 等差形状阈值：b({0,…,q-1}) = q-1（q ≥ 2）。 -/
theorem rb_arith_bThreshold {q : ℕ} (hq : 2 ≤ q) :
    bThreshold (Finset.Icc 0 ((q : ℤ) - 1)) (q - 1) = q - 1 := by
  have hcard := rb_arith_card hq
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hle : bThreshold (Finset.Icc 0 ((q : ℤ) - 1)) (q - 1) ≤ q := by
      unfold bThreshold
      rw [hcard]
      exact Nat.findGreatest_le q
    have heq : bThreshold (Finset.Icc 0 ((q : ℤ) - 1)) (q - 1) = q := by omega
    have hspec : 1 ∈ periods (Edge (Finset.Icc 0 ((q : ℤ) - 1)) (q - 1)
        (bThreshold (Finset.Icc 0 ((q : ℤ) - 1)) (q - 1))) :=
      Nat.findGreatest_spec
        (P := fun k => 1 ∈ periods (Edge (Finset.Icc 0 ((q : ℤ) - 1)) (q - 1) k))
        (m := q - 1) (n := (Finset.Icc 0 ((q : ℤ) - 1)).card)
        (by rw [hcard]; omega) (rb_arith_one_mem hq)
    rw [heq] at hspec
    exact rb_arith_one_not_mem hq hspec
  · unfold bThreshold
    exact Nat.le_findGreatest
      (P := fun k => 1 ∈ periods (Edge (Finset.Icc 0 ((q : ℤ) - 1)) (q - 1) k))
      (by rw [hcard]; omega) (rb_arith_one_mem hq)

end Rb
