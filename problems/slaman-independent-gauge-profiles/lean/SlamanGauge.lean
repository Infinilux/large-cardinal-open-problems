/-
整题形式化：Slaman 独立规范函数族（problems/slaman-independent-gauge-profiles）。
覆盖原文全部结论：紧零测集 K、同胚 F:2^ω×2^ω→K、连续单射 x↦h_x（严格递增、
公共 doubling 常数、h_x(r)/r→∞）、0<H^{h_x}(K_x)<∞、H^{h_x}(K∖K_x)=0、
迹等式 (2)、|ran I|=2^𝔠、Borel S 时 A_S Borel。
路线按原文：坐标调度（标记+块 B_s，ℓ_s=L_s+m+2，此处阶段 m≥0 对应原文 m+1）、
三进制 Cantor 编码、规范函数在 3^{-k} 处取 2^{-b_x(k)} 线性插值、
质量分布下界、补集纤维的整块计数上界。
noncomputable 仅因 Nat.find、tsum、实数运算本身不可计算，无 noncomputable 实例构造。
-/
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.ENNReal.Lemmas


open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Sig

/-! ## 1. 坐标调度 -/

/-- 阶段 m 的起始坐标（原文阶段 m+1）。 -/
def sig_T : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 ^ (2 ^ (m + 1)) * (sig_T m + m + 3) - (m + 2)

/-- 阶段 m 中块 s 的起始坐标 L_s。 -/
def sig_bs (m s : ℕ) : ℕ := 2 ^ s * (sig_T m + m + 3) - (m + 2)

/-- 块长 ℓ_s = L_s + m + 2（原文 ℓ_s = L_s + (m+1) + 1）。 -/
def sig_ell (m s : ℕ) : ℕ := sig_bs m s + m + 2

lemma sig_bs_zero (m : ℕ) : sig_bs m 0 = sig_T m + 1 := by
  simp only [sig_bs, pow_zero, one_mul]
  omega

lemma sig_bs_succ (m s : ℕ) : sig_bs m (s + 1) = sig_bs m s + sig_ell m s := by
  have h1 : m + 2 ≤ 2 ^ s * (sig_T m + m + 3) := by
    calc m + 2 ≤ sig_T m + m + 3 := by omega
      _ ≤ 2 ^ s * (sig_T m + m + 3) :=
          Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) s)
  have h2 : sig_bs m (s + 1) = 2 * (2 ^ s * (sig_T m + m + 3)) - (m + 2) := by
    unfold sig_bs; rw [pow_succ]; ring_nf
  unfold sig_ell sig_bs at *
  omega

lemma sig_bs_strictMono (m : ℕ) : StrictMono (sig_bs m) :=
  strictMono_nat_of_lt_succ fun s => by
    rw [sig_bs_succ]; unfold sig_ell; omega

lemma sig_bs_mono (m : ℕ) : Monotone (sig_bs m) := (sig_bs_strictMono m).monotone

lemma sig_T_succ (m : ℕ) : sig_T (m + 1) = sig_bs m (2 ^ (m + 1)) := rfl

lemma sig_T_lt_succ (m : ℕ) : sig_T m < sig_T (m + 1) := by
  rw [sig_T_succ]
  calc sig_T m < sig_bs m 0 := by rw [sig_bs_zero]; omega
    _ ≤ sig_bs m (2 ^ (m + 1)) := sig_bs_mono m (Nat.zero_le _)

lemma sig_T_strictMono : StrictMono sig_T := strictMono_nat_of_lt_succ sig_T_lt_succ

lemma sig_T_mono : Monotone sig_T := sig_T_strictMono.monotone

lemma sig_T_ge (m : ℕ) : m ≤ sig_T m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
      have := sig_T_lt_succ m
      omega

lemma sig_bs_ge (m s : ℕ) : sig_T m + 1 ≤ sig_bs m s := by
  calc sig_T m + 1 = sig_bs m 0 := (sig_bs_zero m).symm
    _ ≤ sig_bs m s := sig_bs_mono m (Nat.zero_le _)

/-- 坐标 p 所在阶段。 -/
noncomputable def sig_stageOf (p : ℕ) : ℕ :=
  Nat.find (p := fun m => p < sig_T (m + 1)) ⟨p + 1, by
    have h := sig_T_ge (p + 2)
    show p < sig_T (p + 2)
    omega⟩

lemma sig_stageOf_spec (p : ℕ) : p < sig_T (sig_stageOf p + 1) :=
  Nat.find_spec (p := fun m => p < sig_T (m + 1)) _

lemma sig_T_stageOf_le (p : ℕ) : sig_T (sig_stageOf p) ≤ p := by
  rcases Nat.eq_zero_or_pos (sig_stageOf p) with h | h
  · rw [h]; exact Nat.zero_le _
  · have hmin : ¬ p < sig_T (sig_stageOf p - 1 + 1) :=
      Nat.find_min (p := fun m => p < sig_T (m + 1)) (m := sig_stageOf p - 1) _
        (show sig_stageOf p - 1 < sig_stageOf p by omega)
    simp only [Nat.sub_add_cancel h] at hmin
    omega

lemma sig_stageOf_eq_of {p m : ℕ} (h1 : sig_T m ≤ p) (h2 : p < sig_T (m + 1)) :
    sig_stageOf p = m := by
  apply le_antisymm
  · exact Nat.find_min' _ h2
  · by_contra h
    push_neg at h
    have := sig_T_mono (show sig_stageOf p + 1 ≤ m by omega)
    have := sig_stageOf_spec p
    omega

lemma sig_stageOf_T (m : ℕ) : sig_stageOf (sig_T m) = m :=
  sig_stageOf_eq_of le_rfl (sig_T_lt_succ m)

lemma sig_stageOf_le (p : ℕ) : sig_stageOf p ≤ p :=
  le_trans (sig_T_ge _) (sig_T_stageOf_le p)

lemma sig_stageOf_mono : Monotone sig_stageOf := by
  intro p q hpq
  by_contra h
  push_neg at h
  have h1 := sig_T_mono (show sig_stageOf q + 1 ≤ sig_stageOf p by omega)
  have h2 := sig_T_stageOf_le p
  have h3 := sig_stageOf_spec q
  omega

lemma sig_bs_ge_succ (m s : ℕ) : s + 1 ≤ sig_bs m s := by
  induction s with
  | zero => rw [sig_bs_zero]; omega
  | succ s ih =>
      rw [sig_bs_succ]
      unfold sig_ell
      omega

/-- 阶段 m 内坐标 p 所在块的指标。 -/
noncomputable def sig_blockOf (m p : ℕ) : ℕ :=
  Nat.find (p := fun s => p < sig_bs m (s + 1)) ⟨p, by
    have h := sig_bs_ge_succ m (p + 1)
    omega⟩

lemma sig_blockOf_spec (m p : ℕ) : p < sig_bs m (sig_blockOf m p + 1) :=
  Nat.find_spec (p := fun s => p < sig_bs m (s + 1)) _

lemma sig_bs_blockOf_le {m p : ℕ} (h : sig_T m < p) :
    sig_bs m (sig_blockOf m p) ≤ p := by
  rcases Nat.eq_zero_or_pos (sig_blockOf m p) with hb | hb
  · rw [hb, sig_bs_zero]; omega
  · have hmin : ¬ p < sig_bs m (sig_blockOf m p - 1 + 1) :=
      Nat.find_min (p := fun s => p < sig_bs m (s + 1)) (m := sig_blockOf m p - 1) _
        (show sig_blockOf m p - 1 < sig_blockOf m p by omega)
    simp only [Nat.sub_add_cancel hb] at hmin
    omega

lemma sig_blockOf_eq_of {m p s : ℕ} (h1 : sig_bs m s ≤ p)
    (h2 : p < sig_bs m (s + 1)) : sig_blockOf m p = s := by
  apply le_antisymm
  · exact Nat.find_min' _ h2
  · by_contra h
    push_neg at h
    have := sig_bs_mono m (show sig_blockOf m p + 1 ≤ s by omega)
    have := sig_blockOf_spec m p
    omega

/-- 前缀 x↾m 的二进制编码。 -/
def sig_code (x : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sig_code x m + (if x m then 2 ^ m else 0)

lemma sig_code_lt (x : ℕ → Bool) (m : ℕ) : sig_code x m < 2 ^ m := by
  induction m with
  | zero => simp [sig_code]
  | succ m ih =>
      unfold sig_code
      split <;> simp [pow_succ] <;> omega

lemma sig_code_eq_iff {x u : ℕ → Bool} {m : ℕ} :
    sig_code x m = sig_code u m ↔ ∀ i < m, x i = u i := by
  induction m with
  | zero =>
      exact ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => rfl⟩
  | succ m ih =>
      constructor
      · intro h i hi
        unfold sig_code at h
        have hmod : sig_code x m = sig_code u m := by
          have e1 : (sig_code x m + (if x m then 2 ^ m else 0)) % 2 ^ m
              = sig_code x m := by
            split
            · rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod,
                Nat.mod_eq_of_lt (sig_code_lt x m)]
            · simp [Nat.mod_eq_of_lt (sig_code_lt x m)]
          have e2 : (sig_code u m + (if u m then 2 ^ m else 0)) % 2 ^ m
              = sig_code u m := by
            split
            · rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod,
                Nat.mod_eq_of_lt (sig_code_lt u m)]
            · simp [Nat.mod_eq_of_lt (sig_code_lt u m)]
          rw [← e1, ← e2, h]
        have hbit : x m = u m := by
          rw [hmod] at h
          have hpos : 0 < 2 ^ m := pow_pos (by norm_num) m
          have hbit' : (if x m then 2 ^ m else 0) = (if u m then 2 ^ m else 0) := by
            omega
          cases hx : x m <;> cases hu : u m
          · rfl
          · simp only [hx, hu, Bool.false_eq_true, ite_false, ite_true] at hbit'
            omega
          · simp only [hx, hu, ite_true, Bool.false_eq_true, ite_false] at hbit'
            omega
          · rfl
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact ih.mp hmod i hi
        · exact hbit
      · intro h
        unfold sig_code
        rw [ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi)),
          h m (Nat.lt_succ_self m)]

lemma sig_code_ne_of_ne {x u : ℕ → Bool} {j m : ℕ} (hjm : j ≤ m)
    (h : ∃ i < j, x i ≠ u i) : sig_code x m ≠ sig_code u m := by
  intro heq
  obtain ⟨i, hi, hne⟩ := h
  exact hne (sig_code_eq_iff.mp heq i (lt_of_lt_of_le hi hjm))

/-- 坐标 p 对分支 x 是自由坐标：位于块 B_{x↾(m+1)} 内。 -/
def sig_Free (x : ℕ → Bool) (p : ℕ) : Prop :=
  sig_T (sig_stageOf p) < p ∧
    sig_blockOf (sig_stageOf p) p = sig_code x (sig_stageOf p + 1)

noncomputable instance (x : ℕ → Bool) (p : ℕ) : Decidable (sig_Free x p) := by
  unfold sig_Free
  infer_instance

lemma sig_free_of_block {x : ℕ → Bool} {m p : ℕ}
    (h1 : sig_bs m (sig_code x (m + 1)) ≤ p)
    (h2 : p < sig_bs m (sig_code x (m + 1) + 1)) : sig_Free x p := by
  have hcode : sig_code x (m + 1) < 2 ^ (m + 1) := sig_code_lt x _
  have hstage : sig_stageOf p = m := by
    apply sig_stageOf_eq_of
    · have := sig_bs_ge m (sig_code x (m + 1)); omega
    · rw [sig_T_succ]
      exact lt_of_lt_of_le h2 (sig_bs_mono m (by omega))
  unfold sig_Free
  rw [hstage]
  exact ⟨by have := sig_bs_ge m (sig_code x (m + 1)); omega,
    sig_blockOf_eq_of h1 h2⟩

lemma sig_free_block_range {x : ℕ → Bool} {p : ℕ} (h : sig_Free x p) :
    sig_bs (sig_stageOf p) (sig_code x (sig_stageOf p + 1)) ≤ p ∧
      p < sig_bs (sig_stageOf p) (sig_code x (sig_stageOf p + 1) + 1) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · rw [← h2]; exact sig_bs_blockOf_le h1
  · rw [← h2]; exact sig_blockOf_spec _ _

lemma sig_free_congr {x u : ℕ → Bool} {p : ℕ}
    (h : ∀ i < sig_stageOf p + 1, x i = u i) : sig_Free x p ↔ sig_Free u p := by
  unfold sig_Free
  rw [sig_code_eq_iff.mpr h]

/-- b_x(k)：前 k 个坐标中自由坐标个数。 -/
noncomputable def sig_b (x : ℕ → Bool) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (sig_Free x)).card

lemma sig_b_zero (x : ℕ → Bool) : sig_b x 0 = 0 := by simp [sig_b]

lemma sig_b_succ (x : ℕ → Bool) (k : ℕ) :
    sig_b x (k + 1) = sig_b x k + (if sig_Free x k then 1 else 0) := by
  classical
  unfold sig_b
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp), add_comm]
  · simp

lemma sig_b_mono (x : ℕ → Bool) : Monotone (sig_b x) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [sig_b_succ]
  split <;> omega

lemma sig_b_le (x : ℕ → Bool) (k : ℕ) : sig_b x k ≤ k := by
  classical
  unfold sig_b
  exact le_trans (Finset.card_filter_le _ _) (by simp)

lemma sig_b_lt_of_free {x : ℕ → Bool} {p q : ℕ} (hpq : p < q)
    (h : sig_Free x p) : sig_b x p < sig_b x q := by
  have h1 : sig_b x (p + 1) = sig_b x p + 1 := by
    rw [sig_b_succ, if_pos h]
  have h2 := sig_b_mono x (show p + 1 ≤ q by omega)
  omega

lemma sig_exists_free_b_eq {x : ℕ → Bool} {k j : ℕ} (hj : j < sig_b x k) :
    ∃ p < k, sig_Free x p ∧ sig_b x p = j := by
  induction k with
  | zero => simp [sig_b_zero] at hj
  | succ k ih =>
      by_cases hf : sig_Free x k
      · rw [sig_b_succ, if_pos hf] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · obtain ⟨p, hp, hfp, hbp⟩ := ih hj
          exact ⟨p, Nat.lt_succ_of_lt hp, hfp, hbp⟩
        · exact ⟨k, Nat.lt_succ_self k, hf, hj.symm⟩
      · rw [sig_b_succ, if_neg hf, add_zero] at hj
        obtain ⟨p, hp, hfp, hbp⟩ := ih hj
        exact ⟨p, Nat.lt_succ_of_lt hp, hfp, hbp⟩

lemma sig_b_T_ge (x : ℕ → Bool) (m : ℕ) : m ≤ sig_b x (sig_T m) := by
  classical
  unfold sig_b
  calc m = (Finset.range m).card := by simp
    _ ≤ _ := Finset.card_le_card_of_injOn (fun j => sig_bs j (sig_code x (j + 1))) ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    constructor
    · calc sig_bs j (sig_code x (j + 1))
          < sig_bs j (sig_code x (j + 1) + 1) := sig_bs_strictMono j (by omega)
        _ ≤ sig_T (j + 1) := by
            rw [sig_T_succ]
            exact sig_bs_mono j (by
              have := sig_code_lt x (j + 1); omega)
        _ ≤ sig_T m := sig_T_mono (by omega)
    · exact sig_free_of_block le_rfl (sig_bs_strictMono j (by omega))
  · intro j1 hj1 j2 hj2 heq
    have key : ∀ {a b : ℕ}, a < b →
        sig_bs a (sig_code x (a + 1)) ≠ sig_bs b (sig_code x (b + 1)) := by
      intro a b hab heq'
      have h1 : sig_bs a (sig_code x (a + 1)) < sig_T (a + 1) := by
        calc sig_bs a (sig_code x (a + 1))
            < sig_bs a (sig_code x (a + 1) + 1) := sig_bs_strictMono a (by omega)
          _ ≤ sig_T (a + 1) := by
              rw [sig_T_succ]
              exact sig_bs_mono a (by have := sig_code_lt x (a + 1); omega)
      have h2 : sig_T b < sig_bs b (sig_code x (b + 1)) := by
        have := sig_bs_ge b (sig_code x (b + 1)); omega
      have h3 := sig_T_mono (show a + 1 ≤ b by omega)
      omega
    rcases lt_trichotomy j1 j2 with hlt | heq' | hgt
    · exact absurd heq (key hlt)
    · exact heq'
    · exact absurd heq.symm (key hgt)

lemma sig_b_block_ge (x : ℕ → Bool) (m : ℕ) :
    sig_ell m (sig_code x (m + 1)) ≤
      sig_b x (sig_bs m (sig_code x (m + 1) + 1)) := by
  classical
  unfold sig_b
  have hsub : Finset.Ico (sig_bs m (sig_code x (m + 1)))
        (sig_bs m (sig_code x (m + 1) + 1)) ⊆
      (Finset.range (sig_bs m (sig_code x (m + 1) + 1))).filter (sig_Free x) := by
    intro p hp
    simp only [Finset.mem_Ico] at hp
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hp.2, sig_free_of_block hp.1 hp.2⟩
  calc sig_ell m (sig_code x (m + 1))
      = (Finset.Ico (sig_bs m (sig_code x (m + 1)))
          (sig_bs m (sig_code x (m + 1) + 1))).card := by
        rw [Nat.card_Ico, sig_bs_succ]
        omega
    _ ≤ _ := Finset.card_le_card hsub

lemma sig_b_congr {x u : ℕ → Bool} {k : ℕ} (h : ∀ i < k, x i = u i) :
    sig_b x k = sig_b u k := by
  classical
  unfold sig_b
  congr 1
  apply Finset.filter_congr
  intro p hp
  simp only [Finset.mem_range] at hp
  apply sig_free_congr
  intro i hi
  apply h
  have := sig_stageOf_le p
  omega

lemma sig_b_tendsto (x : ℕ → Bool) : Tendsto (sig_b x) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro m
  exact Filter.eventually_atTop.mpr
    ⟨sig_T m, fun n hn => le_trans (sig_b_T_ge x m) (sig_b_mono x hn)⟩

/-- 编码序列 z(x,y)。 -/
noncomputable def sig_z (x y : ℕ → Bool) (p : ℕ) : Bool :=
  if p = sig_T (sig_stageOf p) then x (sig_stageOf p)
  else if sig_Free x p then y (sig_b x p)
  else false

lemma sig_z_marker (x y : ℕ → Bool) (m : ℕ) : sig_z x y (sig_T m) = x m := by
  unfold sig_z
  rw [sig_stageOf_T, if_pos rfl]

lemma sig_z_free {x y : ℕ → Bool} {p : ℕ} (h : sig_Free x p) :
    sig_z x y p = y (sig_b x p) := by
  unfold sig_z
  rw [if_neg (by intro heq; have h1 := h.1; omega), if_pos h]

lemma sig_z_zero_block {x y : ℕ → Bool} {m s p : ℕ}
    (hs : s ≠ sig_code x (m + 1)) (hslt : s < 2 ^ (m + 1))
    (h1 : sig_bs m s ≤ p) (h2 : p < sig_bs m (s + 1)) :
    sig_z x y p = false := by
  have hstage : sig_stageOf p = m := by
    apply sig_stageOf_eq_of
    · have := sig_bs_ge m s; omega
    · rw [sig_T_succ]
      exact lt_of_lt_of_le h2 (sig_bs_mono m (by omega))
  unfold sig_z
  rw [if_neg (by
    intro heq
    rw [hstage] at heq
    have := sig_bs_ge m s
    omega), if_neg]
  intro hf
  obtain ⟨-, hf2⟩ := hf
  rw [hstage, sig_blockOf_eq_of h1 h2] at hf2
  exact hs hf2

lemma sig_z_depends {x y u v : ℕ → Bool} {p : ℕ}
    (hx : ∀ i < sig_stageOf p + 1, x i = u i)
    (hy : ∀ i < p + 1, y i = v i) : sig_z x y p = sig_z u v p := by
  unfold sig_z
  by_cases hm : p = sig_T (sig_stageOf p)
  · rw [if_pos hm, if_pos hm, hx _ (Nat.lt_succ_self _)]
  · rw [if_neg hm, if_neg hm]
    by_cases hf : sig_Free x p
    · have hf' : sig_Free u p := (sig_free_congr hx).mp hf
      rw [if_pos hf, if_pos hf']
      have hb : sig_b x p = sig_b u p := by
        classical
        unfold sig_b
        congr 1
        apply Finset.filter_congr
        intro q hq
        simp only [Finset.mem_range] at hq
        apply sig_free_congr
        intro i hi
        apply hx
        have := sig_stageOf_mono (le_of_lt hq)
        omega
      rw [hb]
      apply hy
      have := sig_b_le u p
      omega
    · have hf' : ¬ sig_Free u p := fun h => hf ((sig_free_congr hx).mpr h)
      rw [if_neg hf, if_neg hf']

lemma sig_cylinder_open (k : ℕ) (a : ℕ → Bool) :
    IsOpen {z : ℕ → Bool | ∀ i < k, z i = a i} := by
  have heq : {z : ℕ → Bool | ∀ i < k, z i = a i} =
      ⋂ i ∈ Finset.range k, {z : ℕ → Bool | z i = a i} := by
    ext z
    simp [Finset.mem_range]
  rw [heq]
  apply isOpen_biInter_finset
  intro i _
  exact (@isOpen_discrete Bool _ _ {a i}).preimage
      (continuous_apply (A := fun _ : ℕ => Bool) i)

/-- 有限依赖的 Bool 值函数连续。 -/
lemma sig_continuous_of_finite_dep {f : (ℕ → Bool) → (ℕ → Bool) → Bool}
    {M N : ℕ}
    (hdep : ∀ x y u v, (∀ i < M, x i = u i) → (∀ i < N, y i = v i) →
      f x y = f u v) :
    Continuous (fun p : (ℕ → Bool) × (ℕ → Bool) => f p.1 p.2) := by
  let g : (Fin M → Bool) × (Fin N → Bool) → Bool := fun q =>
    f (fun i => if h : i < M then q.1 ⟨i, h⟩ else false)
      (fun i => if h : i < N then q.2 ⟨i, h⟩ else false)
  have hg : Continuous g := continuous_of_discreteTopology
  have hr : Continuous (fun p : (ℕ → Bool) × (ℕ → Bool) =>
      ((fun i : Fin M => p.1 i), (fun i : Fin N => p.2 i))) := by
    apply Continuous.prodMk
    · exact continuous_pi fun i =>
        (continuous_apply (A := fun _ : ℕ => Bool) (i : ℕ)).comp continuous_fst
    · exact continuous_pi fun i =>
        (continuous_apply (A := fun _ : ℕ => Bool) (i : ℕ)).comp continuous_snd
  have heq : (fun p : (ℕ → Bool) × (ℕ → Bool) => f p.1 p.2) =
      g ∘ (fun p => ((fun i : Fin M => p.1 i), (fun i : Fin N => p.2 i))) := by
    funext p
    simp only [Function.comp_apply, g]
    apply hdep
    · intro i hi; simp [hi]
    · intro i hi; simp [hi]
  rw [heq]
  exact hg.comp hr

lemma sig_z_continuous :
    Continuous (fun p : (ℕ → Bool) × (ℕ → Bool) => sig_z p.1 p.2) := by
  apply continuous_pi
  intro p
  apply sig_continuous_of_finite_dep (f := fun x y => sig_z x y p)
    (M := sig_stageOf p + 1) (N := p + 1)
  intro x y u v hx hy
  exact sig_z_depends hx hy

lemma sig_z_injective {x y u v : ℕ → Bool} (h : sig_z x y = sig_z u v) :
    x = u ∧ y = v := by
  have hx : x = u := by
    funext m
    have := congrFun h (sig_T m)
    rwa [sig_z_marker, sig_z_marker] at this
  subst hx
  refine ⟨rfl, ?_⟩
  funext j
  obtain ⟨k, hk⟩ : ∃ k, j < sig_b x k := by
    have := sig_b_tendsto x
    rw [Filter.tendsto_atTop] at this
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (this (j + 1))
    exact ⟨k, by have := hk k le_rfl; omega⟩
  obtain ⟨p, -, hf, hb⟩ := sig_exists_free_b_eq hk
  have := congrFun h p
  rw [sig_z_free hf, sig_z_free hf, hb] at this
  exact this

/-! ## 2. Cantor 编码 -/

/-- 三进制 Cantor 编码 c(z) = Σ 2z(i)3^{-i-1}。 -/
noncomputable def sig_c (z : ℕ → Bool) : ℝ :=
  ∑' i, (if z i then (2 : ℝ) else 0) / 3 ^ (i + 1)

lemma sig_c_term_nonneg (z : ℕ → Bool) (i : ℕ) :
    0 ≤ (if z i then (2 : ℝ) else 0) / 3 ^ (i + 1) := by
  split <;> positivity

lemma sig_c_term_le (z : ℕ → Bool) (i : ℕ) :
    (if z i then (2 : ℝ) else 0) / 3 ^ (i + 1) ≤ 2 / 3 ^ (i + 1) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  split <;> norm_num

lemma sig_bound_eq (i : ℕ) : (2 : ℝ) / 3 ^ (i + 1) = (2 / 3) * (1 / 3) ^ i := by
  rw [pow_succ, div_pow, one_pow]
  ring

lemma sig_summable_bound : Summable (fun i => (2 : ℝ) / 3 ^ (i + 1)) := by
  simp only [sig_bound_eq]
  exact Summable.mul_left _ (summable_geometric_of_lt_one (by norm_num) (by norm_num))

lemma sig_c_summable (z : ℕ → Bool) :
    Summable (fun i => (if z i then (2 : ℝ) else 0) / 3 ^ (i + 1)) :=
  Summable.of_nonneg_of_le (sig_c_term_nonneg z) (sig_c_term_le z) sig_summable_bound

lemma sig_tsum_bound_tail (k : ℕ) :
    ∑' j, (2 : ℝ) / 3 ^ (k + j + 1) = (1 / 3) ^ k := by
  have heq : (fun j => (2 : ℝ) / 3 ^ (k + j + 1)) =
      fun j => (1 / 3) ^ k * ((2 / 3) * (1 / 3) ^ j) := by
    funext j
    have hexp : k + j + 1 = k + (j + 1) := by ring
    rw [hexp, pow_add, div_pow, one_pow, pow_succ, div_pow, one_pow]
    ring
  rw [heq, tsum_mul_left]
  have hgeo : ∑' j, (2 / 3 : ℝ) * (1 / 3) ^ j = 1 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [hgeo, mul_one]

lemma sig_c_nonneg (z : ℕ → Bool) : 0 ≤ sig_c z :=
  tsum_nonneg (sig_c_term_nonneg z)

lemma sig_c_le_one (z : ℕ → Bool) : sig_c z ≤ 1 := by
  calc sig_c z ≤ ∑' i, (2 : ℝ) / 3 ^ (i + 1) :=
        (sig_c_summable z).tsum_le_tsum (sig_c_term_le z) sig_summable_bound
    _ = 1 := by
        have := sig_tsum_bound_tail 0
        simpa using this

lemma sig_c_diff_abs_le (z w : ℕ → Bool) (i : ℕ) :
    |(if z i then (2 : ℝ) else 0) / 3 ^ (i + 1) -
      (if w i then (2 : ℝ) else 0) / 3 ^ (i + 1)| ≤ 2 / 3 ^ (i + 1) := by
  rw [abs_sub_le_iff]
  constructor <;>
    · have h1 := sig_c_term_nonneg z i
      have h2 := sig_c_term_le z i
      have h3 := sig_c_term_nonneg w i
      have h4 := sig_c_term_le w i
      linarith

lemma sig_c_tail_abs_le (z w : ℕ → Bool) (k : ℕ) :
    |∑' j, ((if z (k + j) then (2 : ℝ) else 0) / 3 ^ (k + j + 1) -
      (if w (k + j) then (2 : ℝ) else 0) / 3 ^ (k + j + 1))| ≤ (1 / 3) ^ k := by
  have hsumm : Summable (fun j => |(if z (k + j) then (2 : ℝ) else 0) / 3 ^ (k + j + 1) -
      (if w (k + j) then (2 : ℝ) else 0) / 3 ^ (k + j + 1)|) := by
    apply Summable.of_nonneg_of_le (fun j => abs_nonneg _)
    · intro j
      calc |_| ≤ (2 : ℝ) / 3 ^ (k + j + 1) := sig_c_diff_abs_le z w (k + j)
        _ ≤ (2 : ℝ) / 3 ^ (j + 1) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            exact pow_le_pow_right₀ (by norm_num) (by omega)
    · exact sig_summable_bound
  calc |∑' j, _| = ‖∑' j, ((if z (k + j) then (2 : ℝ) else 0) / 3 ^ (k + j + 1) -
        (if w (k + j) then (2 : ℝ) else 0) / 3 ^ (k + j + 1))‖ := by
        rw [Real.norm_eq_abs]
    _ ≤ ∑' j, ‖(if z (k + j) then (2 : ℝ) else 0) / 3 ^ (k + j + 1) -
        (if w (k + j) then (2 : ℝ) else 0) / 3 ^ (k + j + 1)‖ :=
        norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using hsumm)
    _ ≤ ∑' j, (2 : ℝ) / 3 ^ (k + j + 1) :=
        Summable.tsum_le_tsum (fun j => by
          rw [Real.norm_eq_abs]
          exact sig_c_diff_abs_le z w (k + j))
          (by simpa [Real.norm_eq_abs] using hsumm)
          (Summable.of_nonneg_of_le (fun j => by positivity)
            (fun j => div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (pow_le_pow_right₀ (by norm_num) (by omega : j + 1 ≤ k + j + 1)))
            sig_summable_bound)
    _ = (1 / 3) ^ k := sig_tsum_bound_tail k

lemma sig_c_sub_eq (z w : ℕ → Bool) (k : ℕ) :
    sig_c z - sig_c w =
      (∑ i ∈ Finset.range k, ((if z i then (2 : ℝ) else 0) / 3 ^ (i + 1) -
        (if w i then (2 : ℝ) else 0) / 3 ^ (i + 1))) +
      ∑' j, ((if z (k + j) then (2 : ℝ) else 0) / 3 ^ (k + j + 1) -
        (if w (k + j) then (2 : ℝ) else 0) / 3 ^ (k + j + 1)) := by
  have hsub : Summable (fun i => (if z i then (2 : ℝ) else 0) / 3 ^ (i + 1) -
      (if w i then (2 : ℝ) else 0) / 3 ^ (i + 1)) :=
    (sig_c_summable z).sub (sig_c_summable w)
  unfold sig_c
  rw [← ((sig_c_summable z).hasSum.sub (sig_c_summable w).hasSum).tsum_eq,
    ← hsub.sum_add_tsum_nat_add k]
  congr 1
  apply tsum_congr
  intro j
  rw [add_comm j k]

lemma sig_c_abs_sub_le {z w : ℕ → Bool} {k : ℕ}
    (h : ∀ i < k, z i = w i) : |sig_c z - sig_c w| ≤ (1 / 3) ^ k := by
  rw [sig_c_sub_eq z w k]
  have hsum : (∑ i ∈ Finset.range k, ((if z i then (2 : ℝ) else 0) / 3 ^ (i + 1) -
      (if w i then (2 : ℝ) else 0) / 3 ^ (i + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [h i (Finset.mem_range.mp hi)]
    ring
  rw [hsum, zero_add]
  exact sig_c_tail_abs_le z w k

lemma sig_c_separation {z w : ℕ → Bool} {i : ℕ}
    (hbefore : ∀ j < i, z j = w j) (hi : z i ≠ w i) :
    (1 / 3) ^ (i + 1) ≤ |sig_c z - sig_c w| := by
  rw [sig_c_sub_eq z w (i + 1)]
  have hsum : (∑ j ∈ Finset.range (i + 1),
        ((if z j then (2 : ℝ) else 0) / 3 ^ (j + 1) -
          (if w j then (2 : ℝ) else 0) / 3 ^ (j + 1))) =
      (if z i then (2 : ℝ) else 0) / 3 ^ (i + 1) -
        (if w i then (2 : ℝ) else 0) / 3 ^ (i + 1) := by
    rw [Finset.sum_range_succ]
    have : (∑ j ∈ Finset.range i,
        ((if z j then (2 : ℝ) else 0) / 3 ^ (j + 1) -
          (if w j then (2 : ℝ) else 0) / 3 ^ (j + 1))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hbefore j (Finset.mem_range.mp hj)]
      ring
    rw [this, zero_add]
  rw [hsum]
  have htail := sig_c_tail_abs_le z w (i + 1)
  have hterm : |(if z i then (2 : ℝ) else 0) / 3 ^ (i + 1) -
      (if w i then (2 : ℝ) else 0) / 3 ^ (i + 1)| = 2 / 3 ^ (i + 1) := by
    rcases Bool.eq_false_or_eq_true (z i) with hz | hz <;>
      rcases Bool.eq_false_or_eq_true (w i) with hw | hw
    · exact absurd (by rw [hz, hw]) hi
    · simp only [hz, hw, ite_true, Bool.false_eq_true, ite_false]
      rw [zero_div, sub_zero]
      exact abs_of_nonneg (by positivity)
    · simp only [hz, hw, Bool.false_eq_true, ite_false, ite_true]
      rw [zero_div, zero_sub, abs_neg]
      exact abs_of_nonneg (by positivity)
    · exact absurd (by rw [hz, hw]) hi
  have h1 : (1 / 3 : ℝ) ^ (i + 1) = 1 / 3 ^ (i + 1) := by
    rw [div_pow, one_pow]
  calc (1 / 3 : ℝ) ^ (i + 1)
      = 2 / 3 ^ (i + 1) - (1 / 3) ^ (i + 1) := by rw [h1]; ring
    _ ≤ |_| - |∑' j, ((if z (i + 1 + j) then (2 : ℝ) else 0) / 3 ^ (i + 1 + j + 1) -
          (if w (i + 1 + j) then (2 : ℝ) else 0) / 3 ^ (i + 1 + j + 1))| := by
        rw [hterm]; linarith [htail]
    _ ≤ |((if z i then (2 : ℝ) else 0) / 3 ^ (i + 1) -
          (if w i then (2 : ℝ) else 0) / 3 ^ (i + 1)) +
          ∑' j, ((if z (i + 1 + j) then (2 : ℝ) else 0) / 3 ^ (i + 1 + j + 1) -
            (if w (i + 1 + j) then (2 : ℝ) else 0) / 3 ^ (i + 1 + j + 1))| :=
        abs_sub_abs_le_abs_add _ _

lemma sig_c_injective : Function.Injective sig_c := by
  intro z w h
  by_contra hne
  obtain ⟨i0, hi⟩ : ∃ i, z i ≠ w i := by
    by_contra hc
    push_neg at hc
    exact hne (funext hc)
  let i := Nat.find (p := fun i => z i ≠ w i) ⟨i0, hi⟩
  have hi' : z i ≠ w i := Nat.find_spec (p := fun i => z i ≠ w i) ⟨i0, hi⟩
  have hbefore : ∀ j < i, z j = w j := by
    intro j hj
    by_contra hne'
    exact Nat.find_min (p := fun i => z i ≠ w i) ⟨i0, hi⟩ hj hne'
  have hsep := sig_c_separation hbefore hi'
  rw [h, sub_self, abs_zero] at hsep
  have : (0 : ℝ) < (1 / 3) ^ (i + 1) := by positivity
  linarith

lemma sig_c_continuous : Continuous sig_c := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k, (1 / 3 : ℝ) ^ k < ε := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/3 by norm_num)
      (show (1:ℝ)/3 < 1 by norm_num)
    rw [Metric.tendsto_atTop] at h
    obtain ⟨k, hk⟩ := h ε hε
    exact ⟨k, by
      have := hk k le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this⟩
  filter_upwards [sig_cylinder_open k z |>.mem_nhds (fun i _ => rfl)] with w hw
  rw [Real.dist_eq]
  calc |sig_c w - sig_c z| ≤ (1 / 3) ^ k := sig_c_abs_sub_le hw
    _ < ε := hk

/-- F(x,y) = c(z(x,y))。 -/
noncomputable def sig_F (x y : ℕ → Bool) : ℝ := sig_c (sig_z x y)

lemma sig_F_continuous :
    Continuous (fun p : (ℕ → Bool) × (ℕ → Bool) => sig_F p.1 p.2) :=
  sig_c_continuous.comp sig_z_continuous

lemma sig_F_injective {x y u v : ℕ → Bool} (h : sig_F x y = sig_F u v) :
    x = u ∧ y = v :=
  sig_z_injective (sig_c_injective h)

lemma sig_F_mem (x y : ℕ → Bool) : sig_F x y ∈ Set.Icc 0 1 :=
  ⟨sig_c_nonneg _, sig_c_le_one _⟩

/-- K = F 的像。 -/
noncomputable def sig_K : Set ℝ :=
  Set.range (fun p : (ℕ → Bool) × (ℕ → Bool) => sig_F p.1 p.2)

/-- 纤维 K_x。 -/
noncomputable def sig_Kx (x : ℕ → Bool) : Set ℝ :=
  (fun y => sig_F x y) '' Set.univ

lemma sig_Kx_subset_K (x : ℕ → Bool) : sig_Kx x ⊆ sig_K := by
  rintro r ⟨y, -, rfl⟩
  exact ⟨(x, y), rfl⟩

lemma sig_K_eq_iUnion : sig_K = ⋃ x, sig_Kx x := by
  ext r
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨x, y, Set.mem_univ y, rfl⟩
  · intro hr
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hr
    exact sig_Kx_subset_K x hx

lemma sig_K_compact : IsCompact sig_K := by
  haveI : CompactSpace (ℕ → Bool) := Pi.compactSpace
  haveI : CompactSpace ((ℕ → Bool) × (ℕ → Bool)) := inferInstance
  rw [sig_K, ← Set.image_univ]
  exact isCompact_univ.image
    (f := fun p : (ℕ → Bool) × (ℕ → Bool) => sig_F p.1 p.2) sig_F_continuous

lemma sig_z_continuous_snd (x : ℕ → Bool) : Continuous (fun y => sig_z x y) := by
  apply continuous_pi
  intro p
  by_cases hm : p = sig_T (sig_stageOf p)
  · simp only [sig_z, if_pos hm]
    exact continuous_const
  · by_cases hf : sig_Free x p
    · simp only [sig_z, if_neg hm, if_pos hf]
      exact continuous_apply _
    · simp only [sig_z, if_neg hm, if_neg hf]
      exact continuous_const

lemma sig_Kx_compact (x : ℕ → Bool) : IsCompact (sig_Kx x) := by
  haveI : CompactSpace (ℕ → Bool) := Pi.compactSpace
  show IsCompact ((fun y => sig_F x y) '' Set.univ)
  apply IsCompact.image isCompact_univ
  show Continuous (fun y => sig_c (sig_z x y))
  exact sig_c_continuous.comp (sig_z_continuous_snd x)

lemma sig_Kx_disjoint {x u : ℕ → Bool} (h : x ≠ u) :
    Disjoint (sig_Kx x) (sig_Kx u) := by
  rw [Set.disjoint_left]
  rintro r ⟨y, -, rfl⟩ ⟨v, -, hv⟩
  exact h (sig_F_injective hv).1.symm


/-! ## 3. 规范函数 -/

/-- 尺度指标：(1/3)^(k+1) ≤ r 的最小 k（r≤0 时取 0）。 -/
noncomputable def sig_kOf (r : ℝ) : ℕ :=
  if h : r ≤ 0 then 0
  else Nat.find (p := fun k => (1 / 3 : ℝ) ^ (k + 1) ≤ r) (by
    have hr : 0 < r := lt_of_not_ge h
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 3 by norm_num) (show (1 : ℝ) / 3 < 1 by norm_num)
    rw [Metric.tendsto_atTop] at h
    obtain ⟨k, hk⟩ := h r hr
    refine ⟨k, ?_⟩
    have := hk (k + 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this.le)

lemma sig_kOf_spec {r : ℝ} (hr : 0 < r) : (1 / 3 : ℝ) ^ (sig_kOf r + 1) ≤ r := by
  unfold sig_kOf
  rw [dif_neg (not_le.mpr hr)]
  exact Nat.find_spec (p := fun k => (1 / 3 : ℝ) ^ (k + 1) ≤ r) _

lemma sig_kOf_min {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : k < sig_kOf r) :
    ¬ (1 / 3 : ℝ) ^ (k + 1) ≤ r := by
  unfold sig_kOf at hk
  rw [dif_neg (not_le.mpr hr)] at hk
  exact Nat.find_min (p := fun k => (1 / 3 : ℝ) ^ (k + 1) ≤ r) _ hk

lemma sig_kOf_le_of {r : ℝ} {k : ℕ} (h : (1 / 3 : ℝ) ^ (k + 1) ≤ r) :
    sig_kOf r ≤ k := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h
  unfold sig_kOf
  rw [dif_neg (not_le.mpr hr)]
  exact Nat.find_min' (p := fun k => (1 / 3 : ℝ) ^ (k + 1) ≤ r) _ h

lemma sig_kOf_upper {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) : r ≤ (1 / 3 : ℝ) ^ (sig_kOf r) := by
  rcases Nat.eq_zero_or_pos (sig_kOf r) with h | h
  · rw [h]; simpa using hr
  · have hmin := sig_kOf_min hr0 (k := sig_kOf r - 1) (by omega)
    rw [Nat.sub_add_cancel h] at hmin
    exact le_of_not_ge hmin

lemma sig_kOf_eq_of {r : ℝ} {k : ℕ} (h1 : (1 / 3 : ℝ) ^ (k + 1) ≤ r)
    (h2 : r < (1 / 3 : ℝ) ^ k) : sig_kOf r = k := by
  apply le_antisymm (sig_kOf_le_of h1)
  by_contra h
  push Not at h
  have hspec := sig_kOf_spec (lt_of_lt_of_le (by positivity) h1)
  have hpow : (1 / 3 : ℝ) ^ k ≤ (1 / 3) ^ (sig_kOf r + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

lemma sig_kOf_grid {k : ℕ} (hk : 1 ≤ k) : sig_kOf ((1 / 3 : ℝ) ^ k) = k - 1 := by
  apply le_antisymm
  · apply sig_kOf_le_of
    rw [Nat.sub_add_cancel hk]
  · by_contra h
    push Not at h
    have hspec := sig_kOf_spec (by positivity : (0:ℝ) < (1 / 3) ^ k)
    have hpow : (1 / 3 : ℝ) ^ k < (1 / 3) ^ (sig_kOf ((1 / 3 : ℝ) ^ k) + 1) :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith

/-- 第 k 段仿射插值。 -/
noncomputable def sig_affine (x : ℕ → Bool) (k : ℕ) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ (sig_b x (k + 1)) +
    (r - (1 / 3 : ℝ) ^ (k + 1)) *
      ((1 / 2 : ℝ) ^ (sig_b x k) - (1 / 2 : ℝ) ^ (sig_b x (k + 1))) /
      ((1 / 3 : ℝ) ^ k - (1 / 3 : ℝ) ^ (k + 1))

/-- g_x：3^{-k} 处取 2^{-b_x(k)}，线性插值。 -/
noncomputable def sig_g (x : ℕ → Bool) (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else sig_affine x (sig_kOf r) r

lemma sig_affine_left (x : ℕ → Bool) (k : ℕ) :
    sig_affine x k ((1 / 3 : ℝ) ^ (k + 1)) = (1 / 2 : ℝ) ^ (sig_b x (k + 1)) := by
  unfold sig_affine
  simp

lemma sig_affine_right (x : ℕ → Bool) (k : ℕ) :
    sig_affine x k ((1 / 3 : ℝ) ^ k) = (1 / 2 : ℝ) ^ (sig_b x k) := by
  unfold sig_affine
  have hD : (1 / 3 : ℝ) ^ k - (1 / 3 : ℝ) ^ (k + 1) ≠ 0 := by
    have h1 : (0 : ℝ) < (1 / 3) ^ (k + 1) := by positivity
    have h2 : (1 / 3 : ℝ) ^ (k + 1) < (1 / 3) ^ k :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    positivity
  field_simp
  ring

lemma sig_g_grid (x : ℕ → Bool) (k : ℕ) :
    sig_g x ((1 / 3 : ℝ) ^ k) = (1 / 2 : ℝ) ^ (sig_b x k) := by
  unfold sig_g
  rw [if_neg (not_le.mpr (by positivity))]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero]
    have hkOf : sig_kOf (1 : ℝ) = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      apply sig_kOf_le_of
      norm_num
    rw [hkOf]
    have := sig_affine_right x 0
    simpa using this
  · rw [sig_kOf_grid hk]
    have h1 : sig_affine x (k - 1) ((1 / 3 : ℝ) ^ k) =
        (1 / 2 : ℝ) ^ (sig_b x k) := by
      have := sig_affine_left x (k - 1)
      rwa [Nat.sub_add_cancel hk] at this
    rw [h1]

lemma sig_g_eq_affine (x : ℕ → Bool) {k : ℕ} {r : ℝ}
    (h1 : (1 / 3 : ℝ) ^ (k + 1) ≤ r) (h2 : r ≤ (1 / 3 : ℝ) ^ k) :
    sig_g x r = sig_affine x k r := by
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · rw [sig_g_grid, sig_affine_right]
  · unfold sig_g
    rw [if_neg (by
      have : (0 : ℝ) < (1 / 3) ^ (k + 1) := by positivity
      linarith), sig_kOf_eq_of h1 hlt]

lemma sig_affine_bounds {x : ℕ → Bool} {k : ℕ} {r : ℝ}
    (h1 : (1 / 3 : ℝ) ^ (k + 1) ≤ r) (h2 : r ≤ (1 / 3 : ℝ) ^ k) :
    (1 / 2 : ℝ) ^ (sig_b x (k + 1)) ≤ sig_affine x k r ∧
      sig_affine x k r ≤ (1 / 2 : ℝ) ^ (sig_b x k) := by
  set A : ℝ := (1 / 2) ^ (sig_b x (k + 1)) with hA
  set B : ℝ := (1 / 2) ^ (sig_b x k) with hB
  set D : ℝ := (1 / 3) ^ k - (1 / 3) ^ (k + 1) with hD
  have hDpos : 0 < D := by
    rw [hD]
    have hlt : (1 / 3 : ℝ) ^ (k + 1) < (1 / 3) ^ k :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have hAB : A ≤ B := by
    rw [hA, hB]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (sig_b_mono x (by omega))
  have hdiff : sig_affine x k r - A =
      (r - (1 / 3 : ℝ) ^ (k + 1)) * (B - A) / D := by
    unfold sig_affine
    rw [← hA, ← hB, ← hD]
    ring
  have hdiff2 : B - sig_affine x k r =
      ((1 / 3 : ℝ) ^ k - r) * (B - A) / D := by
    unfold sig_affine
    rw [← hA, ← hB, ← hD]
    field_simp
    ring
  constructor
  · have : 0 ≤ sig_affine x k r - A := by
      rw [hdiff]
      apply div_nonneg _ hDpos.le
      exact mul_nonneg (by linarith) (by linarith)
    linarith
  · have : 0 ≤ B - sig_affine x k r := by
      rw [hdiff2]
      apply div_nonneg _ hDpos.le
      exact mul_nonneg (by linarith) (by linarith)
    linarith

lemma sig_affine_mono (x : ℕ → Bool) (k : ℕ) : Monotone (sig_affine x k) := by
  intro r s hrs
  unfold sig_affine
  refine add_le_add le_rfl ?_
  have hD : (0 : ℝ) < (1 / 3) ^ k - (1 / 3) ^ (k + 1) := by
    have hlt : (1 / 3 : ℝ) ^ (k + 1) < (1 / 3) ^ k :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have hS : (0 : ℝ) ≤ (1 / 2) ^ (sig_b x k) - (1 / 2) ^ (sig_b x (k + 1)) := by
    have := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1:ℝ)/2 ≤ 1 by norm_num) (sig_b_mono x (show k ≤ k + 1 by omega))
    linarith
  exact (div_le_div_iff_of_pos_right hD).mpr
    (mul_le_mul_of_nonneg_right (by linarith) hS)

lemma sig_g_bounds {x : ℕ → Bool} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (1 / 2 : ℝ) ^ (sig_b x (sig_kOf r + 1)) ≤ sig_g x r ∧
      sig_g x r ≤ (1 / 2 : ℝ) ^ (sig_b x (sig_kOf r)) := by
  have h1 := sig_kOf_spec hr0
  have h2 := sig_kOf_upper hr0 hr1
  rw [sig_g_eq_affine x h1 h2]
  exact sig_affine_bounds h1 h2

lemma sig_g_nonneg {x : ℕ → Bool} {r : ℝ} (hr : 0 ≤ r) : 0 ≤ sig_g x r := by
  rcases eq_or_lt_of_le hr with rfl | hr0
  · unfold sig_g; simp
  · by_cases hr1 : r ≤ 1
    · exact le_trans (by positivity) (sig_g_bounds hr0 hr1).1
    · have hkOf : sig_kOf r = 0 := by
        apply le_antisymm _ (Nat.zero_le _)
        apply sig_kOf_le_of
        norm_num
        linarith
      unfold sig_g
      rw [if_neg (by linarith), hkOf]
      have h := (sig_affine_bounds (x := x) (k := 0)
        (r := (1 / 3 : ℝ) ^ 0) (by norm_num) le_rfl).1
      -- 仿射段斜率非负，r ≥ 1 处不小于左端值
      unfold sig_affine at *
      have hD : (0 : ℝ) < (1 / 3) ^ 0 - (1 / 3) ^ (0 + 1) := by norm_num
      have hAB : (1 / 2 : ℝ) ^ (sig_b x (0 + 1)) ≤ (1 / 2) ^ (sig_b x 0) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (sig_b_mono x (by omega))
      have hterm : 0 ≤ (r - (1 / 3 : ℝ) ^ (0 + 1)) *
          ((1 / 2 : ℝ) ^ (sig_b x 0) - (1 / 2) ^ (sig_b x (0 + 1))) /
          ((1 / 3 : ℝ) ^ 0 - (1 / 3) ^ (0 + 1)) := by
        apply div_nonneg _ hD.le
        exact mul_nonneg (by norm_num; linarith) (by linarith)
      positivity

lemma sig_g_pos {x : ℕ → Bool} {r : ℝ} (hr : 0 < r) : 0 < sig_g x r := by
  by_cases hr1 : r ≤ 1
  · exact lt_of_lt_of_le (by positivity) (sig_g_bounds hr hr1).1
  · have h1 : sig_g x 1 = 1 := by
      have := sig_g_grid x 0
      simpa [sig_b_zero] using this
    have hmono : sig_g x 1 ≤ sig_g x r := by
      have hkOf : sig_kOf r = 0 := by
        apply le_antisymm _ (Nat.zero_le _)
        apply sig_kOf_le_of
        norm_num
        linarith
      have hkOf1 : sig_kOf (1 : ℝ) = 0 := by
        apply le_antisymm _ (Nat.zero_le _)
        apply sig_kOf_le_of
        norm_num
      have e1 : sig_g x 1 = sig_affine x 0 1 :=
        sig_g_eq_affine x (by norm_num) (by norm_num)
      have e2 : sig_g x r = sig_affine x 0 r := by
        unfold sig_g
        rw [if_neg (by linarith), hkOf]
      rw [e1, e2]
      exact sig_affine_mono x 0 (le_of_not_ge hr1)
    linarith

lemma sig_kOf_antitone {r s : ℝ} (hrs : r ≤ s) (hs : s ≤ 1) (hr : 0 < r) :
    sig_kOf s ≤ sig_kOf r := by
  by_contra h
  push Not at h
  have hspec := sig_kOf_spec hr
  have hmin := sig_kOf_min (lt_of_lt_of_le hr hrs) (k := sig_kOf s - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 0 < sig_kOf s)] at hmin
  have hpow : (1 / 3 : ℝ) ^ (sig_kOf s) ≤ (1 / 3) ^ (sig_kOf r + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact hmin (le_trans hpow (le_trans hspec hrs))

lemma sig_g_monoOn (x : ℕ → Bool) : MonotoneOn (sig_g x) (Set.Icc 0 1) := by
  intro r hr s hs hrs
  simp only [Set.mem_Icc] at hr hs
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · unfold sig_g
    simp only [le_refl, if_true]
    exact sig_g_nonneg hs.1
  · have hk := sig_kOf_antitone hrs hs.2 hr0
    rcases eq_or_lt_of_le hk with hkeq | hklt
    · -- 同段仿射
      have h1r := sig_kOf_spec hr0
      have h2r := sig_kOf_upper hr0 hr.2
      have h1s := sig_kOf_spec (r := s) (by linarith)
      have h2s := sig_kOf_upper (r := s) (by linarith) hs.2
      have e1 := sig_g_eq_affine x h1r h2r
      have e2 := sig_g_eq_affine x h1s h2s
      rw [e1, e2, hkeq]
      exact sig_affine_mono x _ hrs
    · calc sig_g x r ≤ (1 / 2 : ℝ) ^ (sig_b x (sig_kOf r)) :=
            (sig_g_bounds hr0 hr.2).2
        _ ≤ (1 / 2 : ℝ) ^ (sig_b x (sig_kOf s + 1)) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (sig_b_mono x (by omega))
        _ ≤ sig_g x s := (sig_g_bounds (by linarith) hs.2).1

lemma sig_affine_continuous (x : ℕ → Bool) (k : ℕ) :
    Continuous (sig_affine x k) := by
  unfold sig_affine
  continuity

lemma sig_g_continuousOn (x : ℕ → Bool) (K : ℕ) :
    ContinuousOn (sig_g x) (Set.Icc ((1 / 3 : ℝ) ^ K) 2) := by
  induction K with
  | zero =>
      have heq : Set.EqOn (sig_g x) (sig_affine x 0) (Set.Icc ((1 / 3 : ℝ) ^ 0) 2) := by
        intro r hr
        simp only [Set.mem_Icc, pow_zero] at hr
        unfold sig_g
        rw [if_neg (by linarith)]
        congr 1
        apply le_antisymm _ (Nat.zero_le _)
        apply sig_kOf_le_of
        norm_num
        linarith
      exact (sig_affine_continuous x 0).continuousOn.congr heq
  | succ K ih =>
      have hunion : Set.Icc ((1 / 3 : ℝ) ^ (K + 1)) 2 =
          Set.Icc ((1 / 3 : ℝ) ^ (K + 1)) ((1 / 3 : ℝ) ^ K) ∪
            Set.Icc ((1 / 3 : ℝ) ^ K) 2 := by
        rw [Set.Icc_union_Icc_eq_Icc]
        · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        · calc (1 / 3 : ℝ) ^ K ≤ 1 := by
                apply pow_le_one₀ (by norm_num) (by norm_num)
            _ ≤ 2 := by norm_num
      rw [hunion]
      apply ContinuousOn.union_of_isClosed _ ih isClosed_Icc isClosed_Icc
      have heq : Set.EqOn (sig_g x) (sig_affine x K)
          (Set.Icc ((1 / 3 : ℝ) ^ (K + 1)) ((1 / 3 : ℝ) ^ K)) := by
        intro r hr
        simp only [Set.mem_Icc] at hr
        exact sig_g_eq_affine x hr.1 hr.2
      exact (sig_affine_continuous x K).continuousOn.congr heq

lemma sig_g_continuous (x : ℕ → Bool) : Continuous (sig_g x) := by
  rw [continuous_iff_continuousAt]
  intro r0
  rcases lt_trichotomy r0 0 with hr0 | rfl | hr0
  · apply ContinuousAt.congr continuousAt_const
    filter_upwards [Iio_mem_nhds hr0] with r hr
    have hr' : r < 0 := hr
    unfold sig_g
    rw [if_pos hr'.le]
  · -- 0 处挤压
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ : ∃ m, (1 / 2 : ℝ) ^ m < ε := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 : ℝ) / 2 < 1 by norm_num)
      rw [Metric.tendsto_atTop] at h
      obtain ⟨m, hm⟩ := h ε hε
      exact ⟨m, by
        have := hm m le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
      (show (0:ℝ) < (1 / 3) ^ (sig_T m) by positivity)] with r hr
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
    have hg0 : sig_g x 0 = 0 := by unfold sig_g; simp
    rw [hg0, Real.dist_eq, sub_zero]
    by_cases hr0 : r ≤ 0
    · unfold sig_g
      simp [hr0, abs_of_nonneg hε.le]
      exact hε
    · push Not at hr0
      have hr1 : r ≤ 1 := by
        have h1 : (1 / 3 : ℝ) ^ (sig_T m) ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        have := abs_lt.mp hr
        linarith
      have hkge : sig_T m ≤ sig_kOf r := by
        by_contra h
        push Not at h
        have hspec := sig_kOf_spec hr0
        have hpow : (1 / 3 : ℝ) ^ (sig_T m) ≤ (1 / 3) ^ (sig_kOf r + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have := abs_lt.mp hr
        linarith
      calc |sig_g x r| = sig_g x r := abs_of_nonneg (sig_g_nonneg hr0.le)
        _ ≤ (1 / 2 : ℝ) ^ (sig_b x (sig_kOf r)) := (sig_g_bounds hr0 hr1).2
        _ ≤ (1 / 2 : ℝ) ^ m :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (le_trans (sig_b_T_ge x m) (sig_b_mono x hkge))
        _ < ε := hm
  · by_cases hr2 : r0 < 2
    · obtain ⟨K, hK⟩ : ∃ K, (1 / 3 : ℝ) ^ K < r0 := by
        have h := tendsto_pow_atTop_nhds_zero_of_lt_one
          (show (0 : ℝ) ≤ 1 / 3 by norm_num) (show (1 : ℝ) / 3 < 1 by norm_num)
        rw [Metric.tendsto_atTop] at h
        obtain ⟨K, hK⟩ := h r0 hr0
        exact ⟨K, by
          have := hK K le_rfl
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this⟩
      exact (sig_g_continuousOn x K).continuousAt
        (Icc_mem_nhds hK hr2)
    · push Not at hr2
      apply ContinuousAt.congr (sig_affine_continuous x 0).continuousAt
      filter_upwards [Ioi_mem_nhds (show (1:ℝ) / 3 < r0 by linarith)] with r hr
      have hr' : (1:ℝ) / 3 < r := hr
      have hkOf : sig_kOf r = 0 := by
        apply le_antisymm _ (Nat.zero_le _)
        apply sig_kOf_le_of
        norm_num
        linarith
      unfold sig_g
      rw [if_neg (by linarith), hkOf]

/-- h_x(r) = (1+r)g_x(r)（r≤1），r≥1 时 2+(r-1)。 -/
noncomputable def sig_h (x : ℕ → Bool) (r : ℝ) : ℝ :=
  (1 + min r 1) * sig_g x (min r 1) + max (r - 1) 0

lemma sig_h_eq_of_le {x : ℕ → Bool} {r : ℝ} (hr : r ≤ 1) :
    sig_h x r = (1 + r) * sig_g x r := by
  unfold sig_h
  rw [min_eq_left hr, max_eq_right (by linarith), add_zero]

lemma sig_h_eq_of_ge {x : ℕ → Bool} {r : ℝ} (hr : 1 ≤ r) :
    sig_h x r = 2 + (r - 1) := by
  unfold sig_h
  rw [min_eq_right hr, max_eq_left (by linarith)]
  have h1 : sig_g x 1 = 1 := by
    have := sig_g_grid x 0
    simpa [sig_b_zero] using this
  rw [h1]
  ring

lemma sig_h_zero (x : ℕ → Bool) : sig_h x 0 = 0 := by
  rw [sig_h_eq_of_le (by norm_num)]
  unfold sig_g
  norm_num

lemma sig_h_pos {x : ℕ → Bool} {r : ℝ} (hr : 0 < r) : 0 < sig_h x r := by
  by_cases hr1 : r ≤ 1
  · rw [sig_h_eq_of_le hr1]
    exact mul_pos (by linarith) (sig_g_pos hr)
  · push Not at hr1
    rw [sig_h_eq_of_ge hr1.le]
    linarith

lemma sig_h_continuous (x : ℕ → Bool) : Continuous (sig_h x) := by
  unfold sig_h
  exact ((continuous_const.add (continuous_id.min continuous_const)).mul
    ((sig_g_continuous x).comp (continuous_id.min continuous_const))).add
    ((continuous_id.sub continuous_const).max continuous_const)

lemma sig_h_strictMonoOn (x : ℕ → Bool) :
    StrictMonoOn (sig_h x) (Set.Ici 0) := by
  intro r hr s hs hrs
  simp only [Set.mem_Ici] at hr hs
  by_cases hs1 : s ≤ 1
  · rcases eq_or_lt_of_le hr with rfl | hr0
    · rw [sig_h_zero]
      exact sig_h_pos hrs
    · rw [sig_h_eq_of_le (le_trans hrs.le hs1), sig_h_eq_of_le hs1]
      calc (1 + r) * sig_g x r ≤ (1 + r) * sig_g x s :=
            mul_le_mul_of_nonneg_left
              (sig_g_monoOn x ⟨hr, le_trans hrs.le hs1⟩ ⟨hs, hs1⟩ hrs.le)
              (by linarith)
        _ < (1 + s) * sig_g x s :=
            mul_lt_mul_of_pos_right (by linarith) (sig_g_pos (by linarith))
  · push Not at hs1
    rw [sig_h_eq_of_ge hs1.le]
    by_cases hr1 : r ≤ 1
    · have h1 : sig_h x r ≤ 2 := by
        rw [sig_h_eq_of_le hr1]
        rcases eq_or_lt_of_le hr with rfl | hr0
        · unfold sig_g; simp
        · calc (1 + r) * sig_g x r ≤ 2 * 1 := by
                gcongr
                · exact sig_g_nonneg hr
                · linarith
                · calc sig_g x r ≤ (1 / 2 : ℝ) ^ (sig_b x (sig_kOf r)) :=
                        (sig_g_bounds hr0 hr1).2
                    _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            _ = 2 := by norm_num
      linarith
    · push Not at hr1
      rw [sig_h_eq_of_ge hr1.le]
      linarith


lemma sig_b_le_b_add (x : ℕ → Bool) (n d : ℕ) :
    sig_b x (n + d) ≤ sig_b x n + d := by
  induction d with
  | zero => simp
  | succ d ih =>
      have heq : n + (d + 1) = (n + d) + 1 := by ring
      rw [heq, sig_b_succ]
      split <;> omega

lemma sig_h_doubling {x : ℕ → Bool} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) :
    sig_h x (2 * r) ≤ 8 * sig_h x r := by
  have h2r : 2 * r ≤ 1 := by linarith
  have hk : sig_kOf r ≤ sig_kOf (2 * r) + 1 := by
    by_contra h
    push Not at h
    have hspec := sig_kOf_spec (r := 2 * r) (by linarith)
    have hupper := sig_kOf_upper hr0 (by linarith)
    have hpow : (1 / 3 : ℝ) ^ (sig_kOf r) ≤
        (1 / 3) ^ (sig_kOf (2 * r) + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow2 : (1 / 3 : ℝ) ^ (sig_kOf (2 * r) + 2) =
        (1 / 3) * (1 / 3) ^ (sig_kOf (2 * r) + 1) := by
      rw [pow_succ]
      ring
    linarith
  have hb : sig_b x (sig_kOf r + 1) ≤ sig_b x (sig_kOf (2 * r)) + 2 := by
    by_cases hle : sig_kOf (2 * r) ≤ sig_kOf r + 1
    · calc sig_b x (sig_kOf r + 1)
          ≤ sig_b x (sig_kOf (2 * r)) + (sig_kOf r + 1 - sig_kOf (2 * r)) := by
            have := sig_b_le_b_add x (sig_kOf (2 * r))
              (sig_kOf r + 1 - sig_kOf (2 * r))
            rwa [Nat.add_sub_cancel' hle] at this
        _ ≤ sig_b x (sig_kOf (2 * r)) + 2 := by omega
    · have := sig_b_mono x (le_of_not_ge hle)
      omega
  have hg : sig_g x (2 * r) ≤ 4 * sig_g x r := by
    calc sig_g x (2 * r) ≤ (1 / 2 : ℝ) ^ (sig_b x (sig_kOf (2 * r))) :=
            (sig_g_bounds (by linarith) h2r).2
      _ = 4 * (1 / 2 : ℝ) ^ (sig_b x (sig_kOf (2 * r)) + 2) := by
            rw [pow_add]
            norm_num
            ring
      _ ≤ 4 * (1 / 2 : ℝ) ^ (sig_b x (sig_kOf r + 1)) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb) (by norm_num)
      _ ≤ 4 * sig_g x r :=
            mul_le_mul_of_nonneg_left (sig_g_bounds hr0 (by linarith)).1
              (by norm_num)
  rw [sig_h_eq_of_le h2r, sig_h_eq_of_le (by linarith)]
  calc (1 + 2 * r) * sig_g x (2 * r)
      ≤ (2 * (1 + r)) * (4 * sig_g x r) :=
        mul_le_mul (by linarith) hg (sig_g_nonneg (by linarith)) (by linarith)
    _ = 8 * ((1 + r) * sig_g x r) := by ring

lemma sig_h_div_tendsto (x : ℕ → Bool) :
    Tendsto (fun r => sig_h x r / r) (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro C
  obtain ⟨K, hK⟩ : ∃ K, C ≤ (1 / 2 : ℝ) * (3 / 2) ^ K := by
    have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 3 / 2 by norm_num)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (h.eventually_ge_atTop (2 * C))
    exact ⟨K, by
      have := hK K le_rfl
      linarith⟩
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < min ((1 / 3 : ℝ) ^ K) 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (by positivity : (0:ℝ) < min ((1 / 3 : ℝ) ^ K) 1))
  filter_upwards [hev, self_mem_nhdsWithin] with r hdist hrIoi
  have hr0 : 0 < r := hrIoi
  have hrK : r < (1 / 3 : ℝ) ^ K := lt_of_lt_of_le hdist (min_le_left _ _)
  have hr1 : r < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hkge : K ≤ sig_kOf r := by
    by_contra h
    push Not at h
    have hspec := sig_kOf_spec hr0
    have hpow : (1 / 3 : ℝ) ^ K ≤ (1 / 3) ^ (sig_kOf r + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  set k := sig_kOf r with hk
  have hg : (1 / 2 : ℝ) ^ (k + 1) ≤ sig_g x r :=
    le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (sig_b_le x (k + 1))) (sig_g_bounds hr0 hr1.le).1
  have hh : sig_g x r ≤ sig_h x r := by
    rw [sig_h_eq_of_le hr1.le, add_mul, one_mul]
    have := mul_nonneg hr0.le (sig_g_nonneg (x := x) hr0.le)
    linarith
  calc C ≤ (1 / 2 : ℝ) * (3 / 2) ^ K := hK
    _ ≤ (1 / 2 : ℝ) * (3 / 2) ^ k :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) hkge) (by norm_num)
    _ = (1 / 2 : ℝ) ^ (k + 1) / (1 / 3 : ℝ) ^ k := by
        rw [eq_div_iff (pow_ne_zero k (by norm_num : (1 / 3 : ℝ) ≠ 0))]
        calc (1 / 2 : ℝ) * (3 / 2) ^ k * (1 / 3) ^ k
            = (1 / 2) * ((3 / 2) * (1 / 3)) ^ k := by
              rw [mul_pow]; ring
          _ = (1 / 2) ^ (k + 1) := by
              norm_num [pow_succ']
    _ ≤ sig_g x r / r := by
        rw [div_le_iff₀ (by positivity : (0:ℝ) < (1 / 3) ^ k),
          div_mul_eq_mul_div, le_div_iff₀ hr0]
        exact mul_le_mul hg (sig_kOf_upper hr0 hr1.le) hr0.le
          (sig_g_nonneg (x := x) hr0.le)
    _ ≤ sig_h x r / r := (div_le_div_iff_of_pos_right hr0).mpr hh

/-- x ↦ h_x|_[0,1]，一致拓扑（有界连续函数）。 -/
noncomputable def sig_gaugeMap (x : ℕ → Bool) :
    BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ((⟨sig_h x, sig_h_continuous x⟩ : C(ℝ, ℝ)).comp
      ⟨Subtype.val, continuous_subtype_val⟩)

lemma sig_gaugeMap_continuous : Continuous sig_gaugeMap := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ : ∃ m, 4 * (1 / 2 : ℝ) ^ m < ε := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 : ℝ) / 2 < 1 by norm_num)
    rw [Metric.tendsto_atTop] at h
    obtain ⟨m, hm⟩ := h (ε / 4) (by linarith)
    exact ⟨m, by
      have := hm m le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      linarith⟩
  filter_upwards [sig_cylinder_open (sig_T m + 1) x |>.mem_nhds
    (fun i _ => rfl)] with u hu
  apply BoundedContinuousFunction.dist_lt_of_nonempty_compact
  intro r
  obtain ⟨hr0, hr1⟩ := r.2
  show dist (sig_h u r) (sig_h x r) < ε
  by_cases hsmall : (r : ℝ) ≤ (1 / 3) ^ (sig_T m + 1)
  · have hbound : ∀ z : ℕ → Bool, sig_h z r ≤ 2 * (1 / 2 : ℝ) ^ m := by
      intro z
      rcases eq_or_lt_of_le hr0 with hr00 | hr00
      · rw [hr00.symm, sig_h_zero]
        positivity
      · have hkge : sig_T m ≤ sig_kOf r := by
          by_contra h
          push Not at h
          have hspec := sig_kOf_spec hr00
          have hpow : (1 / 3 : ℝ) ^ (sig_T m + 1) ≤
              (1 / 3) ^ (sig_kOf r + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hlt : (1 / 3 : ℝ) ^ (sig_T m + 1) < (1 / 3) ^ (sig_kOf r + 1) := by
            apply pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
            omega
          linarith
        calc sig_h z r = (1 + r) * sig_g z r := sig_h_eq_of_le hr1
          _ ≤ 2 * (1 / 2 : ℝ) ^ m := by
              gcongr
              · exact sig_g_nonneg hr0
              · linarith
              · calc sig_g z r ≤ (1 / 2 : ℝ) ^ (sig_b z (sig_kOf r)) :=
                      (sig_g_bounds hr00 hr1).2
                  _ ≤ (1 / 2 : ℝ) ^ m :=
                      pow_le_pow_of_le_one (by norm_num) (by norm_num)
                        (le_trans (sig_b_T_ge z m) (sig_b_mono z hkge))
    rw [Real.dist_eq]
    calc |sig_h u r - sig_h x r|
        ≤ sig_h u r + sig_h x r := by
          rw [abs_sub_le_iff]
          constructor <;>
            · have h1 := sig_h_pos (x := u) (r := (r : ℝ))
              have h2 := sig_h_pos (x := x) (r := (r : ℝ))
              by_cases hr00 : (r : ℝ) = 0
              · rw [hr00, sig_h_zero, sig_h_zero]
                simp
              · have hpos : 0 < (r : ℝ) := lt_of_le_of_ne hr0 (Ne.symm hr00)
                have := h1 hpos
                have := h2 hpos
                linarith
      _ ≤ 4 * (1 / 2 : ℝ) ^ m := by
          have h1 := hbound u
          have h2 := hbound x
          linarith
      _ < ε := hm
  · push Not at hsmall
    have hgeq : sig_g u r = sig_g x r := by
      have hk_le : sig_kOf r ≤ sig_T m := sig_kOf_le_of hsmall.le
      unfold sig_g
      rw [if_neg (by
        have : (0 : ℝ) < (1 / 3) ^ (sig_T m + 1) := by positivity
        linarith), if_neg (by
        have : (0 : ℝ) < (1 / 3) ^ (sig_T m + 1) := by positivity
        linarith)]
      have hb1 : sig_b u (sig_kOf r) = sig_b x (sig_kOf r) :=
        sig_b_congr (fun i hi => hu i (by omega))
      have hb2 : sig_b u (sig_kOf r + 1) = sig_b x (sig_kOf r + 1) :=
        sig_b_congr (fun i hi => hu i (by omega))
      unfold sig_affine
      rw [hb1, hb2]
    have hheq : sig_h u r = sig_h x r := by
      rw [sig_h_eq_of_le hr1, sig_h_eq_of_le hr1, hgeq]
    rw [hheq, dist_self]
    exact hε

end Sig
