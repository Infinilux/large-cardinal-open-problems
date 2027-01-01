/-
§2 判据充分性：按周期分划 ⇒ 到有限有向图的 Borel 同态。
单片构造：T=S^p 的 marker 集给出间隔 d∈[K,2K) 的返回步行区间，
相位 r=val(a x) 把 x 对齐到 y=S^{-r}x，h(x) 取长度 p·d 返回步行
在偏移 p·s+r 处的顶点（s 为 y 到前一 marker 的 T-距离）。
s、d 用 Nat.find 定义，纤维可测性由有限情形并集得到。
-/
import RbPeriod
import RbMarker
import RbStatement
import Mathlib.Data.Finset.Prod

namespace Rb

attribute [local instance] Classical.propDecidable

variable {X V : Type*} [MeasurableSpace X] [Fintype V] [DecidableEq V]
  {E : V → V → Prop}

/-- 置换迭代的加法公式。 -/
theorem rb_perm_iter_add {Y : Type*} (T : Equiv.Perm Y) (m n : ℤ) (x : Y) :
    (T ^ (m + n)) x = (T ^ m) ((T ^ n) x) := by
  rw [zpow_add]; rfl

/-- 步行展开为顶点序列。 -/
theorem rb_walk_seq {n : ℕ} {a b : V} (w : Walk E n a b) :
    ∃ seq : ℕ → V, seq 0 = a ∧ seq n = b ∧
      ∀ i < n, E (seq i) (seq (i + 1)) := by
  induction w with
  | nil a => exact ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @cons a b c n h _ ih =>
    obtain ⟨seq, h0, hn, hedge⟩ := ih
    refine ⟨fun i => if i = 0 then a else seq (i - 1), rfl, ?_, ?_⟩
    · simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      have : n + 1 - 1 = n := by omega
      rw [this]; exact hn
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · simp only [↓reduceIte, Nat.zero_add, Nat.add_eq_zero_iff, Nat.one_ne_zero,
          and_false, Nat.add_sub_cancel]
        rw [h0]; exact h
      · have e1 : i + 1 - 1 = i := by omega
        have e2 : ¬ (i + 1 = 0) := by omega
        have e3 : ¬ (i = 0) := by omega
        simp only [e3, e2, ↓reduceIte, e1]
        simpa [Nat.sub_add_cancel hi'] using hedge (i - 1) (by omega)

/-- 单片同态：p-循环片 Y 上、v 为周期 p 的圈上顶点时，
存在在 Y 上满足边关系、且纤维与 Y 之交可测的 h。 -/
theorem rb_piece_hom (A : Action X) (p : ℕ) (Y : Set X) (hY : PCyclic A p Y)
    (v : V) (hv : Cyclic E v) (hvp : periodAt E v = p) :
    ∃ h : X → V, (∀ x ∈ Y, E (h x) (h (A.S x))) ∧
      ∀ w, MeasurableSet (Y ∩ h ⁻¹' {w}) := by
  obtain ⟨hYinv, hYmeas, a, ha_meas, ha_step⟩ := hY
  have hp : 0 < p := hvp ▸ periodAt_pos v
  haveI : NeZero p := ⟨hp.ne'⟩
  obtain ⟨N0, hN0⟩ := exists_eventually_walk_mul_period hv
  set K := max N0 1 with hKdef
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKN : N0 ≤ K := le_max_left _ _
  -- T = S^p 的 marker 集
  set T : Equiv.Perm X := A.S ^ p with hTdef
  have hTiter : ∀ j : ℤ, ∀ x, (T ^ j) x = (A.S ^ ((p : ℤ) * j)) x := by
    intro j x
    rw [hTdef, ← zpow_natCast A.S p, ← zpow_mul]
  have hTmeas : ∀ j : ℤ, Measurable ((T ^ j : Equiv.Perm X) : X → X) := by
    intro j
    have he : ((T ^ j : Equiv.Perm X) : X → X)
        = ((A.S ^ ((p : ℤ) * j) : Equiv.Perm X) : X → X) := funext (hTiter j)
    rw [he]; exact A.measurable_iter _
  obtain ⟨M, hMmeas, hMsep, hMsynd⟩ := rb_marker A T
    (by simpa using hTmeas 1)
    (by
      have he : ((T.symm : Equiv.Perm X) : X → X)
          = ((T ^ (-1 : ℤ) : Equiv.Perm X) : X → X) := by
        ext x; simp
      rw [he]; exact hTmeas (-1))
    (by
      intro n hn x
      rw [hTiter]
      exact A.free _ (mul_ne_zero (by exact_mod_cast hp.ne') hn) x)
    K hK
  -- sOf y：y 到前一 marker 的 T-距离（最小的 s 使 T^{-s} y ∈ M）
  have hs_ex : ∀ y, ∃ s, s < 2 * K ∧ (T ^ (-(s : ℤ))) y ∈ M := by
    intro y
    obtain ⟨j, hj, hjM⟩ := hMsynd ((T ^ (-((K : ℤ) - 1))) y)
    have hj1 : -(K : ℤ) < j ∧ j < K := by
      constructor <;> omega
    refine ⟨(-(j - ((K : ℤ) - 1))).toNat, by omega, ?_⟩
    have he : (-(((-(j - ((K : ℤ) - 1))).toNat : ℕ) : ℤ)) = j + (-((K : ℤ) - 1)) := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [he, rb_perm_iter_add]
    exact hjM
  set sOf : X → ℕ := fun y => Nat.find (hs_ex y) with hsOfdef
  have hs_spec : ∀ y, sOf y < 2 * K ∧ (T ^ (-(sOf y : ℤ))) y ∈ M :=
    fun y => Nat.find_spec (hs_ex y)
  have hs_min : ∀ y, ∀ s' < sOf y, (T ^ (-(s' : ℤ))) y ∉ M := by
    intro y s' hs' hmem
    exact Nat.find_min (hs_ex y) hs' ⟨by have := (hs_spec y).1; omega, hmem⟩
  have hs_eq : ∀ y s, s < 2 * K → (T ^ (-(s : ℤ))) y ∈ M →
      (∀ s' < s, (T ^ (-(s' : ℤ))) y ∉ M) → sOf y = s := by
    intro y s hs2 hmem hmin
    have hle : sOf y ≤ s := Nat.find_min' (hs_ex y) ⟨hs2, hmem⟩
    rcases lt_or_eq_of_le hle with h | h
    · exact absurd (hs_spec y).2 (hmin _ h)
    · exact h
  -- dOf y：前一 marker 到下一 marker 的 T-间隔
  have hd_ex : ∀ y, ∃ d, 0 < d ∧ d < 2 * K ∧
      (T ^ (d : ℤ)) ((T ^ (-(sOf y : ℤ))) y) ∈ M := by
    intro y
    obtain ⟨j, hj, hjM⟩ := hMsynd ((T ^ (K : ℤ)) ((T ^ (-(sOf y : ℤ))) y))
    have hj1 : -(K : ℤ) < j ∧ j < K := by constructor <;> omega
    refine ⟨(j + (K : ℤ)).toNat, by omega, by omega, ?_⟩
    have he : (((j + (K : ℤ)).toNat : ℕ) : ℤ) = j + (K : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    rw [he, rb_perm_iter_add]
    exact hjM
  set dOf : X → ℕ := fun y => Nat.find (hd_ex y) with hdOfdef
  have hd_spec : ∀ y, 0 < dOf y ∧ dOf y < 2 * K ∧
      (T ^ (dOf y : ℤ)) ((T ^ (-(sOf y : ℤ))) y) ∈ M :=
    fun y => Nat.find_spec (hd_ex y)
  have hd_min : ∀ y, ∀ d', 0 < d' → d' < dOf y →
      (T ^ (d' : ℤ)) ((T ^ (-(sOf y : ℤ))) y) ∉ M := by
    intro y d' hd'pos hd'lt hmem
    exact Nat.find_min (hd_ex y) hd'lt
      ⟨hd'pos, by have := (hd_spec y).2.1; omega, hmem⟩
  have hd_eq : ∀ y d, 0 < d → d < 2 * K →
      (T ^ (d : ℤ)) ((T ^ (-(sOf y : ℤ))) y) ∈ M →
      (∀ d', 0 < d' → d' < d →
        (T ^ (d' : ℤ)) ((T ^ (-(sOf y : ℤ))) y) ∉ M) → dOf y = d := by
    intro y d hdpos hd2 hmem hmin
    have hle : dOf y ≤ d := Nat.find_min' (hd_ex y) ⟨hdpos, hd2, hmem⟩
    rcases lt_or_eq_of_le hle with h | h
    · exact absurd (hd_spec y).2.2 (hmin _ (hd_spec y).1 h)
    · exact h
  have hd_ge : ∀ y, K ≤ dOf y := by
    intro y
    have h := hMsep _ (hs_spec y).2 (dOf y : ℤ)
      (by exact_mod_cast (hd_spec y).1.ne') (hd_spec y).2.2
    simpa using h
  have hs_lt_d : ∀ y, sOf y < dOf y := by
    intro y
    by_contra hle
    push_neg at hle
    apply hs_min y (sOf y - dOf y) (by have := (hd_spec y).1; omega)
    have he : (-((sOf y - dOf y : ℕ) : ℤ)) = (dOf y : ℤ) + (-(sOf y : ℤ)) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [he, rb_perm_iter_add]
    exact (hd_spec y).2.2
  -- T 前进一步时 sOf、dOf 的变化
  have hTback : ∀ (s : ℕ) (y : X),
      (T ^ (-((s + 1 : ℕ) : ℤ))) (T y) = (T ^ (-(s : ℤ))) y := by
    intro s y
    have h1 : T y = (T ^ (1 : ℤ)) y := by simp
    rw [h1, ← rb_perm_iter_add]
    congr 2; push_cast; ring
  have hTfwd : ∀ (s : ℕ) (y : X),
      (T ^ ((s + 1 : ℕ) : ℤ)) ((T ^ (-(s : ℤ))) y) = T y := by
    intro s y
    rw [← rb_perm_iter_add]
    have h1 : T y = (T ^ (1 : ℤ)) y := by simp
    rw [h1]
    congr 2; push_cast; ring
  have hshift_s : ∀ y, sOf (T y)
      = if sOf y + 1 = dOf y then 0 else sOf y + 1 := by
    intro y
    by_cases hcase : sOf y + 1 = dOf y
    · rw [if_pos hcase]
      apply hs_eq
      · omega
      · simp only [Nat.cast_zero, neg_zero, zpow_zero, Equiv.Perm.coe_one, id_eq]
        have he : T y = (T ^ (dOf y : ℤ)) ((T ^ (-(sOf y : ℤ))) y) := by
          rw [← hcase]; exact (hTfwd (sOf y) y).symm
        rw [he]; exact (hd_spec y).2.2
      · intro s' hs'
        exact absurd hs' (Nat.not_lt_zero s')
    · rw [if_neg hcase]
      have hlt : sOf y + 1 < dOf y := by
        have := hs_lt_d y; omega
      apply hs_eq
      · have := (hd_spec y).2.1; omega
      · rw [hTback]; exact (hs_spec y).2
      · intro s' hs' hmem
        rcases Nat.eq_zero_or_pos s' with rfl | hs'pos
        · simp only [Nat.cast_zero, neg_zero, zpow_zero, Equiv.Perm.coe_one,
            id_eq] at hmem
          apply hd_min y (sOf y + 1) (by omega) hlt
          rw [hTfwd]; exact hmem
        · apply hs_min y (s' - 1) (by omega)
          have he : (T ^ (-((s' - 1 : ℕ) : ℤ))) y
              = (T ^ (-(s' : ℤ))) (T y) := by
            have h1 : T y = (T ^ (1 : ℤ)) y := by simp
            rw [h1, ← rb_perm_iter_add]
            congr 2
            rw [Nat.cast_sub hs'pos]; push_cast; ring
          rw [he]; exact hmem
  have hshift_d : ∀ y, sOf y + 1 < dOf y → dOf (T y) = dOf y := by
    intro y hlt
    have hs' : sOf (T y) = sOf y + 1 := by
      rw [hshift_s, if_neg (by omega)]
    apply hd_eq
    · exact (hd_spec y).1
    · exact (hd_spec y).2.1
    · rw [hs', hTback]; exact (hd_spec y).2.2
    · intro d' hd'pos hd'lt
      rw [hs', hTback]; exact hd_min y d' hd'pos hd'lt
  -- 每种间隔 d 预选一条长度 p·d 的返回步行序列
  have hseq_ex : ∀ d, ∃ seq : ℕ → V, seq 0 = v ∧
      (K ≤ d → d < 2 * K → seq (p * d) = v ∧
        ∀ i < p * d, E (seq i) (seq (i + 1))) := by
    intro d
    by_cases hd : K ≤ d ∧ d < 2 * K
    · have hw : Walk E (p * d) v v := by
        have h := hN0 d (le_trans hKN hd.1)
        rw [hvp] at h
        rwa [mul_comm] at h
      obtain ⟨seq, h0, hn, he⟩ := rb_walk_seq hw
      exact ⟨seq, h0, fun _ _ => ⟨hn, he⟩⟩
    · exact ⟨fun _ => v, rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hd⟩
  choose seqOf hseq using hseq_ex
  set yOf : X → X := fun x => (A.S ^ (-((a x).val : ℤ))) x with hyOfdef
  refine ⟨fun x => seqOf (dOf (yOf x)) (p * sOf (yOf x) + (a x).val), ?_, ?_⟩
  · -- 边关系：偏移每次 +1，区间末端跳回 v
    intro x hx
    dsimp only
    set r := (a x).val with hrdef
    set y := yOf x with hydef
    set s := sOf y with hsdef
    set d := dOf y with hddef
    have hrp : r < p := ZMod.val_lt _
    have hax : ((r : ℕ) : ZMod p) = a x := ZMod.natCast_zmod_val _
    have haSx : a (A.S x) = a x + 1 := ha_step x hx
    have hsd : s < d := hs_lt_d y
    have hdK : K ≤ d := hd_ge y
    have hd2 : d < 2 * K := (hd_spec y).2.1
    have ho_lt : p * s + r < p * d := by
      calc p * s + r < p * s + p := by omega
        _ = p * (s + 1) := by ring
        _ ≤ p * d := Nat.mul_le_mul_left p hsd
    by_cases hcase : r + 1 < p
    · have hval : (a (A.S x)).val = r + 1 := by
        have he : a (A.S x) = ((r + 1 : ℕ) : ZMod p) := by
          rw [haSx, ← hax]; push_cast; ring
        rw [he]; exact ZMod.val_natCast_of_lt hcase
      have hy' : yOf (A.S x) = y := by
        show (A.S ^ (-((a (A.S x)).val : ℤ))) (A.S x) = y
        rw [hval, hydef]
        show (A.S ^ (-((r + 1 : ℕ) : ℤ))) (A.S x)
          = (A.S ^ (-((a x).val : ℤ))) x
        have h1 : A.S x = (A.S ^ (1 : ℤ)) x := by simp
        rw [h1, ← A.iter_add]
        congr 2
        rw [← hrdef]; push_cast; ring
      rw [hy', hval, ← hsdef, ← hddef]
      have he : p * s + (r + 1) = (p * s + r) + 1 := by ring
      rw [he]
      exact ((hseq d).2 hdK hd2).2 _ ho_lt
    · have hr1 : r + 1 = p := by omega
      have hval : (a (A.S x)).val = 0 := by
        have he : a (A.S x) = 0 := by
          rw [haSx, ← hax]
          have : ((r : ℕ) : ZMod p) + 1 = ((p : ℕ) : ZMod p) := by
            rw [← hr1]; push_cast; ring
          rw [this]; exact ZMod.natCast_self p
        rw [he]; exact ZMod.val_zero
      have hy' : yOf (A.S x) = T y := by
        show (A.S ^ (-((a (A.S x)).val : ℤ))) (A.S x) = T y
        rw [hval]
        simp only [Nat.cast_zero, neg_zero, zpow_zero, Equiv.Perm.coe_one, id_eq]
        rw [hydef]
        show A.S x = T ((A.S ^ (-((a x).val : ℤ))) x)
        have he : T ((A.S ^ (-((a x).val : ℤ))) x) = (A.S ^ (1 : ℤ)) x := by
          rw [← zpow_one T, hTiter, ← A.iter_add]
          congr 2
          have hpr : (p : ℤ) = (r : ℤ) + 1 := by exact_mod_cast hr1.symm
          rw [← hrdef]; omega
        rw [he, A.iter_one]
      rw [hy', hval]
      by_cases hcase2 : s + 1 = d
      · have hs' : sOf (T y) = 0 := by rw [hshift_s, if_pos hcase2]
        rw [hs']
        simp only [mul_zero, zero_add]
        rw [(hseq (dOf (T y))).1]
        have ho1 : (p * s + r) + 1 = p * d := by
          calc (p * s + r) + 1 = p * s + p := by omega
            _ = p * (s + 1) := by ring
            _ = p * d := by rw [hcase2]
        have hedge := ((hseq d).2 hdK hd2).2 (p * s + r) ho_lt
        rwa [ho1, ((hseq d).2 hdK hd2).1] at hedge
      · have hlt : s + 1 < d := by omega
        have hs' : sOf (T y) = s + 1 := by rw [hshift_s, if_neg hcase2]
        have hd' : dOf (T y) = d := hshift_d y hlt
        rw [hs', hd']
        have he : p * (s + 1) + 0 = (p * s + r) + 1 := by
          have e : p * (s + 1) = p * s + p := by ring
          omega
        rw [he]
        exact ((hseq d).2 hdK hd2).2 _ ho_lt
  · -- 可测性：纤维是有限个 (r,s,d) 情形集之并
    intro w
    -- {y | sOf y = s ∧ dOf y = d} 可测：marker 条件有限交
    have hsd_meas : ∀ s d, s < 2 * K → K ≤ d → d < 2 * K →
        MeasurableSet {y | sOf y = s ∧ dOf y = d} := by
      intro s d hs2 hdK hd2
      have heq : {y | sOf y = s ∧ dOf y = d} =
          ((fun y => (T ^ (-(s : ℤ))) y) ⁻¹' M ∩
            ⋂ s' ∈ Finset.range s, ((fun y => (T ^ (-(s' : ℤ))) y) ⁻¹' M)ᶜ) ∩
          ((fun y => (T ^ ((d : ℤ) - (s : ℤ))) y) ⁻¹' M ∩
            ⋂ d' ∈ Finset.Ico 1 d,
              ((fun y => (T ^ ((d' : ℤ) - (s : ℤ))) y) ⁻¹' M)ᶜ) := by
        ext y
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_compl_iff, Set.mem_iInter, Finset.mem_range,
          Finset.mem_Ico]
        constructor
        · rintro ⟨rfl, rfl⟩
          refine ⟨⟨(hs_spec y).2, fun s' hs' => hs_min y s' hs'⟩, ?_,
            fun d' hd' hmem => ?_⟩
          · have he : (T ^ ((dOf y : ℤ) - (sOf y : ℤ))) y
                = (T ^ (dOf y : ℤ)) ((T ^ (-(sOf y : ℤ))) y) := by
              rw [← rb_perm_iter_add]; congr 2
            rw [he]; exact (hd_spec y).2.2
          · apply hd_min y d' hd'.1 hd'.2
            have he : (T ^ (d' : ℤ)) ((T ^ (-(sOf y : ℤ))) y)
                = (T ^ ((d' : ℤ) - (sOf y : ℤ))) y := by
              rw [← rb_perm_iter_add]; congr 2
            rw [he]; exact hmem
        · rintro ⟨⟨hmem, hmin⟩, hdmem, hdmin⟩
          have hs' : sOf y = s := hs_eq y s hs2 hmem hmin
          refine ⟨hs', hd_eq y d (by omega) hd2 ?_ ?_⟩
          · rw [hs']
            have he : (T ^ (d : ℤ)) ((T ^ (-(s : ℤ))) y)
                = (T ^ ((d : ℤ) - (s : ℤ))) y := by
              rw [← rb_perm_iter_add]; congr 2
            rw [he]; exact hdmem
          · intro d' hd'pos hd'lt
            rw [hs']
            have he : (T ^ (d' : ℤ)) ((T ^ (-(s : ℤ))) y)
                = (T ^ ((d' : ℤ) - (s : ℤ))) y := by
              rw [← rb_perm_iter_add]; congr 2
            rw [he]; exact hdmin d' ⟨hd'pos, hd'lt⟩
      rw [heq]
      apply MeasurableSet.inter
      · apply MeasurableSet.inter
        · exact hMmeas.preimage (hTmeas _)
        · exact MeasurableSet.biInter (Finset.range s).countable_toSet
            (fun s' _ => (hMmeas.preimage (hTmeas _)).compl)
      · apply MeasurableSet.inter
        · exact hMmeas.preimage (hTmeas _)
        · exact MeasurableSet.biInter (Finset.Ico 1 d).countable_toSet
            (fun d' _ => (hMmeas.preimage (hTmeas _)).compl)
    -- 有限指标集与情形集
    set F : Finset (ℕ × ℕ × ℕ) :=
      (Finset.range p ×ˢ (Finset.range (2 * K) ×ˢ Finset.Ico K (2 * K))).filter
        (fun t => seqOf t.2.2 (p * t.2.1 + t.1) = w) with hFdef
    set piece : ℕ × ℕ × ℕ → Set X := fun t =>
      Y ∩ (a ⁻¹' {((t.1 : ℕ) : ZMod p)}) ∩
        ((fun x => (A.S ^ (-(t.1 : ℤ))) x) ⁻¹'
          {y | sOf y = t.2.1 ∧ dOf y = t.2.2}) with hpiecedef
    have hFmem : ∀ t : ℕ × ℕ × ℕ, t ∈ F ↔
        t.1 < p ∧ t.2.1 < 2 * K ∧ K ≤ t.2.2 ∧ t.2.2 < 2 * K ∧
          seqOf t.2.2 (p * t.2.1 + t.1) = w := by
      intro t
      simp only [hFdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_Ico]
      exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩,
        fun h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩⟩
    have hpiece_meas : ∀ t ∈ F, MeasurableSet (piece t) := by
      intro t ht
      obtain ⟨-, hs2, hdK, hd2, -⟩ := (hFmem t).mp ht
      show MeasurableSet (Y ∩ (a ⁻¹' {((t.1 : ℕ) : ZMod p)}) ∩
        ((fun x => (A.S ^ (-(t.1 : ℤ))) x) ⁻¹'
          {y | sOf y = t.2.1 ∧ dOf y = t.2.2}))
      exact (hYmeas.inter (ha_meas _)).inter
        ((hsd_meas _ _ hs2 hdK hd2).preimage (A.measurable_iter _))
    have heq : Y ∩ (fun x => seqOf (dOf (yOf x))
          (p * sOf (yOf x) + (a x).val)) ⁻¹' {w}
        = ⋃ t ∈ F, piece t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_iUnion]
      constructor
      · rintro ⟨hxY, hxw⟩
        refine ⟨((a x).val, sOf (yOf x), dOf (yOf x)), ?_, ?_⟩
        · rw [hFmem]
          exact ⟨ZMod.val_lt _, (hs_spec _).1, hd_ge _, (hd_spec _).2.1, hxw⟩
        · show x ∈ Y ∩ (a ⁻¹' {(((a x).val : ℕ) : ZMod p)}) ∩
            ((fun x => (A.S ^ (-((a x).val : ℤ))) x) ⁻¹'
              {y | sOf y = sOf (yOf x) ∧ dOf y = dOf (yOf x)})
          refine ⟨⟨hxY, ?_⟩, ⟨rfl, rfl⟩⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          exact (ZMod.natCast_zmod_val (a x)).symm
      · rintro ⟨t, htF, htpiece⟩
        obtain ⟨hr, -, -, -, hseqw⟩ := (hFmem t).mp htF
        obtain ⟨⟨hxY, hax⟩, hsd⟩ : x ∈ Y ∩ (a ⁻¹' {((t.1 : ℕ) : ZMod p)}) ∩
            ((fun x => (A.S ^ (-(t.1 : ℤ))) x) ⁻¹'
              {y | sOf y = t.2.1 ∧ dOf y = t.2.2}) := htpiece
        refine ⟨hxY, ?_⟩
        have hval : (a x).val = t.1 := by
          have he : a x = ((t.1 : ℕ) : ZMod p) := hax
          rw [he]; exact ZMod.val_natCast_of_lt hr
        have hy : yOf x = (A.S ^ (-(t.1 : ℤ))) x := by
          show (A.S ^ (-((a x).val : ℤ))) x = _
          rw [hval]
        rw [hy, hsd.1, hsd.2, hval]
        exact hseqw
    rw [heq]
    exact MeasurableSet.biUnion F.countable_toSet hpiece_meas

/-- §2 判据充分性：按周期分划 ⇒ 存在 Borel 同态。 -/
theorem rb_sufficiency (A : Action X) (E : V → V → Prop)
    (hpart : PeriodPartition A E) : ∃ h, Hom A E h := by
  obtain ⟨Y, hYcyc, hYdisj, hYcov⟩ := hpart
  by_cases hV : Nonempty V
  · obtain ⟨v0⟩ := hV
    -- 每片的 h_p（p ∉ periods 时取常值，不使用）
    have hpiece : ∀ p, ∃ h : X → V,
        p ∈ periods E → (∀ x ∈ Y p, E (h x) (h (A.S x))) ∧
          ∀ w, MeasurableSet (Y p ∩ h ⁻¹' {w}) := by
      intro p
      by_cases hp : p ∈ periods E
      · obtain ⟨v, hv, hvp⟩ : ∃ v, Cyclic E v ∧ periodAt E v = p := by
          have h := hp
          simp only [periods, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at h
          obtain ⟨v, hv, hvp⟩ := h
          exact ⟨v, hv, hvp⟩
        obtain ⟨h, hedge, hmeas⟩ := rb_piece_hom A p (Y p) (hYcyc p hp) v hv hvp
        exact ⟨h, fun _ => ⟨hedge, hmeas⟩⟩
      · exact ⟨fun _ => v0, fun h => absurd h hp⟩
    choose H hH using hpiece
    choose pf hpf using hYcov
    -- 片的唯一性：x ∈ Y p 且 p ∈ periods 时 pf x = p
    have hpf_eq : ∀ x p, p ∈ periods E → x ∈ Y p → pf x = p := by
      intro x p hp hxY
      by_contra hne
      exact Set.disjoint_left.mp
        (hYdisj (pf x) p (hpf x).1 hp hne) (hpf x).2 hxY
    refine ⟨fun x => H (pf x) x, ?_, ?_⟩
    · intro w
      have heq : (fun x => H (pf x) x) ⁻¹' {w}
          = ⋃ p ∈ periods E, (Y p ∩ H p ⁻¹' {w}) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
          Set.mem_inter_iff, Finset.mem_coe]
        constructor
        · intro hx
          exact ⟨pf x, (hpf x).1, (hpf x).2, hx⟩
        · rintro ⟨p, hp, hxY, hxw⟩
          rw [hpf_eq x p hp hxY]; exact hxw
      rw [heq]
      exact MeasurableSet.biUnion (periods E).countable_toSet
        (fun p hp => (hH p hp).2 w)
    · intro x
      dsimp only
      have hSx : pf (A.S x) = pf x :=
        hpf_eq (A.S x) (pf x) (hpf x).1
          (((hYcyc (pf x) (hpf x).1).1 x).mp (hpf x).2)
      rw [hSx]
      exact (hH (pf x) (hpf x).1).1 x (hpf x).2
  · -- V 空则 periods 空，覆盖迫使 X 空
    have hXempty : ∀ x : X, False := by
      intro x
      obtain ⟨p, hp, -⟩ := hYcov x
      simp only [periods, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp
      obtain ⟨v, -, -⟩ := hp
      exact hV ⟨v⟩
    refine ⟨fun x => (hXempty x).elim, ?_, ?_⟩
    · intro w
      have heq : (fun x => (hXempty x).elim) ⁻¹' {w} = ∅ := by
        ext x; exact (hXempty x).elim
      rw [heq]; exact MeasurableSet.empty
    · intro x; exact (hXempty x).elim

end Rb
