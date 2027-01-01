/-
有限有向图周期理论：周期整除返回长度、SCC 内周期一致、
圈分解坐标、返回长度的数值半群（原文 §2 前置）。
注意圈分解坐标的边条件须要求两端都在同一 SCC 内：
仅要求起点在 SCC 内时结论为假（SCC 外的公共后继可被两条
不同相位的边指向）。
-/
import RbCore
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Common

namespace Rb

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {E : V → V → Prop}

/-- 周期恒正：1 是返回长度的公约数且 1 ≤ |V|（v 的存在给出非空）。 -/
theorem periodAt_pos (v : V) : 0 < periodAt E v := by
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  exact Nat.le_findGreatest hcard (fun n _ => one_dvd n)

/-- 周期整除一切返回长度（任意 v，非 cyclic 时返回长度只有 0）。 -/
theorem periodAt_dvd_return {v : V} {n : ℕ} (h : Walk E n v v) :
    periodAt E v ∣ n := by
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hspec := Nat.findGreatest_spec (P := fun d => ∀ n, Walk E n v v → d ∣ n)
    hcard (fun n _ => one_dvd n)
  exact hspec n h

omit [Fintype V] in
/-- 步行按长度拆分：取第 i 步处的中间顶点。 -/
theorem Walk.split {n : ℕ} {a c : V} (w : Walk E n a c) :
    ∀ i ≤ n, ∃ b, Walk E i a b ∧ Walk E (n - i) b c := by
  induction w with
  | nil a =>
    intro i hi
    have : i = 0 := by omega
    subst this
    exact ⟨a, Walk.nil a, Walk.nil a⟩
  | @cons a b c n h w ih =>
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · exact ⟨a, Walk.nil a, by simpa using Walk.cons h w⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi')
      obtain ⟨d, hd₁, hd₂⟩ := ih k (by omega)
      exact ⟨d, Walk.cons h hd₁, by
        have : n + 1 - (k + 1) = n - k := by omega
        rwa [this]⟩

/-- 最短正返回长度不超过 |V|：否则前 |V|+1 个前缀顶点中
必有重复，可抄近路得到更短的正返回。 -/
theorem exists_return_le_card {v : V} (hc : Cyclic E v) :
    ∃ ℓ, 0 < ℓ ∧ ℓ ≤ Fintype.card V ∧ Walk E ℓ v v := by
  obtain ⟨n, hn, hw⟩ := hc
  set ℓ := Nat.find (⟨n, hn, hw⟩ : ∃ m, 0 < m ∧ Walk E m v v) with hℓ
  obtain ⟨hℓpos, hℓwalk⟩ := Nat.find_spec (⟨n, hn, hw⟩ : ∃ m, 0 < m ∧ Walk E m v v)
  refine ⟨ℓ, hℓpos, ?_, hℓwalk⟩
  by_contra hgt
  have hgt : Fintype.card V < ℓ := Nat.lt_of_not_le hgt
  -- 前缀顶点函数
  have hpre : ∀ i : Fin (Fintype.card V + 1),
      ∃ x, Walk E i.val v x ∧ Walk E (ℓ - i.val) x v := fun i =>
    hℓwalk.split i.val (by have := i.isLt; omega)
  choose f hf₁ hf₂ using hpre
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  -- 不妨 i < j
  wlog hlt : i.val < j.val generalizing i j with H
  · exact H j i (Ne.symm hij) hfeq.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hij (Fin.ext h.symm)))
  have hj : j.val ≤ Fintype.card V := Nat.lt_succ_iff.mp j.isLt
  -- 抄近路：前缀到 f i，再接 f j 之后的后缀
  have hwalk : Walk E (i.val + (ℓ - j.val)) v v := by
    have h2 := hf₂ j
    rw [← hfeq] at h2
    exact (hf₁ i).append h2
  have hpos : 0 < i.val + (ℓ - j.val) := by omega
  have hltℓ : i.val + (ℓ - j.val) < ℓ := by omega
  exact Nat.find_min (⟨n, hn, hw⟩ : ∃ m, 0 < m ∧ Walk E m v v) hltℓ ⟨hpos, hwalk⟩

/-- 周期是返回长度的最大公约数：任一公约数整除周期。
lcm(period, d) 仍是公约数且整除最短返回，故 ≤ |V|，
由 findGreatest 的最大性得 lcm ≤ period。 -/
theorem dvd_periodAt {v : V} (hc : Cyclic E v) {d : ℕ}
    (hd : ∀ n, Walk E n v v → d ∣ n) : d ∣ periodAt E v := by
  obtain ⟨ℓ, hℓpos, hℓcard, hℓwalk⟩ := exists_return_le_card hc
  have hp := periodAt_pos (E := E) v
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · obtain ⟨n, hn, hw⟩ := hc
      have := hd n hw
      simp at this
      omega
    · exact h
  set L := Nat.lcm (periodAt E v) d with hL
  have hLpos : 0 < L := Nat.lcm_pos hp hdpos
  have hLdvdℓ : L ∣ ℓ :=
    Nat.lcm_dvd (periodAt_dvd_return hℓwalk) (hd ℓ hℓwalk)
  have hLle : L ≤ Fintype.card V :=
    le_trans (Nat.le_of_dvd hℓpos hLdvdℓ) hℓcard
  have hLspec : ∀ n, Walk E n v v → L ∣ n := fun n hn =>
    Nat.lcm_dvd (periodAt_dvd_return hn) (hd n hn)
  have hLleP : L ≤ periodAt E v :=
    Nat.le_findGreatest (P := fun d => ∀ n, Walk E n v v → d ∣ n) hLle hLspec
  exact Nat.dvd_of_mod_eq_zero (by
    have h1 : periodAt E v ∣ L := Nat.dvd_lcm_left _ _
    have h2 : L = periodAt E v := le_antisymm hLleP (Nat.le_of_dvd hLpos h1)
    rw [← h2]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_lcm_right _ _))

/-- SCC 内任一顶点的返回长度被 v 处周期整除（往返共轭）。 -/
theorem periodAt_dvd_closed {v w : V} (hs : SccEq E v w) {n : ℕ}
    (h : Walk E n w w) : periodAt E v ∣ n := by
  obtain ⟨a, ha⟩ := hs.1
  obtain ⟨b, hb⟩ := hs.2
  have h1 : periodAt E v ∣ a + (n + b) :=
    periodAt_dvd_return (ha.append (h.append hb))
  have h2 : periodAt E v ∣ a + b := periodAt_dvd_return (ha.append hb)
  have h3 := Nat.dvd_sub h1 h2
  have heq : a + (n + b) - (a + b) = n := by omega
  rwa [heq] at h3

omit [Fintype V] in
/-- cyclic 沿 SCC 传播。 -/
theorem cyclic_of_scc {v w : V} (hs : SccEq E v w) (hc : Cyclic E v) :
    Cyclic E w := by
  obtain ⟨a, ha⟩ := hs.2
  obtain ⟨n, hn, hw⟩ := hc
  obtain ⟨b, hb⟩ := hs.1
  exact ⟨a + (n + b), by omega, ha.append (hw.append hb)⟩

/-- 同一 SCC 内周期一致。 -/
theorem periodAt_eq_of_scc {v w : V} (hs : SccEq E v w) (hc : Cyclic E v) :
    periodAt E v = periodAt E w :=
  Nat.dvd_antisymm
    (dvd_periodAt (cyclic_of_scc hs hc) (fun _n hn => periodAt_dvd_closed hs hn))
    (dvd_periodAt hc (fun _n hn => periodAt_dvd_closed ⟨hs.2, hs.1⟩ hn))

/-- 圈分解坐标：a(w) 取任一 v→w 步行长度模 p，不可达取 0；
良定性由返回长度被 p 整除给出。边条件要求两端都在 v 的 SCC 内。 -/
theorem exists_phase_coord {v : V} (_hc : Cyclic E v) :
    ∃ a : V → ZMod (periodAt E v),
      ∀ w u, SccEq E v w → SccEq E v u → E w u → a u = a w + 1 := by
  refine ⟨fun w => if h : Reach E v w then
    ((Classical.choose h : ℕ) : ZMod (periodAt E v)) else 0, ?_⟩
  intro w u hw hu he
  obtain ⟨γ, hγ⟩ := hu.2
  set α := Classical.choose hw.1 with hαdef
  set β := Classical.choose hu.1 with hβdef
  have hα : Walk E α v w := Classical.choose_spec hw.1
  have hβ : Walk E β v u := Classical.choose_spec hu.1
  have hd1 : periodAt E v ∣ (α + 1) + γ :=
    periodAt_dvd_return ((hα.append (Walk.single he)).append hγ)
  have hd2 : periodAt E v ∣ β + γ :=
    periodAt_dvd_return (hβ.append hγ)
  have hmod : α + 1 ≡ β [MOD periodAt E v] :=
    Nat.ModEq.add_right_cancel' γ
      ((Nat.modEq_zero_iff_dvd.mpr hd1).trans (Nat.modEq_zero_iff_dvd.mpr hd2).symm)
  have hcast : ((α + 1 : ℕ) : ZMod (periodAt E v)) = (β : ZMod (periodAt E v)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  simp only [dif_pos hw.1, dif_pos hu.1]
  push_cast at hcast
  exact hcast.symm

omit [Fintype V] in
/-- 返回步行可任意重复。 -/
theorem Walk.mul_return {n : ℕ} {v : V} (h : Walk E n v v) (k : ℕ) :
    Walk E (k * n) v v := by
  induction k with
  | zero => simpa using Walk.nil v
  | succ k ih =>
    rw [Nat.succ_mul]
    exact ih.append h

/-- 返回半群：一切充分大的 p 的倍数都是 v 处返回长度。
除以 p 后，取模某个返回长度 L' 能达到的最小正剩余 d；
d 整除一切缩放返回，故 d = 1，于是有相邻的两个缩放返回
Q、Q+1，二者生成的半群含一切充分大整数。 -/
theorem exists_eventually_walk_mul_period {v : V} (hc : Cyclic E v) :
    ∃ N, ∀ m, N ≤ m → Walk E (m * periodAt E v) v v := by
  set p := periodAt E v with hpdef
  have hp : 0 < p := periodAt_pos v
  -- 缩放返回的加法与倍数封闭性
  have hTadd : ∀ {a b}, Walk E (a * p) v v → Walk E (b * p) v v →
      Walk E ((a + b) * p) v v := by
    intro a b ha hb
    have h := ha.append hb
    rwa [← add_mul] at h
  have hTmul : ∀ {a}, Walk E (a * p) v v → ∀ k, Walk E ((k * a) * p) v v := by
    intro a ha k
    have h := ha.mul_return k
    rwa [← mul_assoc] at h
  obtain ⟨ℓ, hℓpos, hw⟩ := hc
  obtain ⟨L', hL'⟩ := periodAt_dvd_return hw
  have hL'pos : 0 < L' := by
    rcases Nat.eq_zero_or_pos L' with h | h
    · rw [h, mul_zero] at hL'; omega
    · exact h
  have hL'T : Walk E (L' * p) v v := by
    rw [mul_comm, ← hL']; exact hw
  -- 最小正剩余
  have hex : ∃ d, 0 < d ∧ ∃ t, Walk E (t * p) v v ∧ t ≡ d [MOD L'] :=
    ⟨L', hL'pos, L', hL'T, Nat.ModEq.refl L'⟩
  set d := Nat.find hex with hddef
  obtain ⟨hdpos, t_d, ht_d, htdmod⟩ := Nat.find_spec hex
  have hdvd : ∀ t, Walk E (t * p) v v → d ∣ t := by
    intro t ht
    rcases Nat.eq_zero_or_pos (t % d) with hr | hr
    · exact Nat.dvd_of_mod_eq_zero hr
    · exfalso
      have hrlt : t % d < d := Nat.mod_lt t hdpos
      -- s = t - (t/d)·d (mod L')，且 s 是缩放返回
      set s := t + ((t / d) * (L' - 1)) * t_d with hsdef
      have hsT : Walk E (s * p) v v := hTadd ht (hTmul ht_d _)
      have h1 : ((L' - 1 : ℕ) : ZMod L') = -1 := by
        have h2 : ((L' - 1 : ℕ) : ZMod L') + 1 = 0 := by
          have h3 : (L' - 1) + 1 = L' := Nat.sub_add_cancel hL'pos
          calc ((L' - 1 : ℕ) : ZMod L') + 1
              = (((L' - 1) + 1 : ℕ) : ZMod L') := by push_cast; ring
            _ = (L' : ZMod L') := by rw [h3]
            _ = 0 := ZMod.natCast_self L'
        exact eq_neg_of_add_eq_zero_left h2
      have htdcast : (t_d : ZMod L') = (d : ZMod L') :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr htdmod
      have htcast : (t : ZMod L') = (t / d : ℕ) * (d : ZMod L') + (t % d : ℕ) := by
        conv_lhs => rw [← Nat.div_add_mod t d]
        push_cast
        ring
      have hsmod : s ≡ t % d [MOD L'] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        show (s : ZMod L') = ((t % d : ℕ) : ZMod L')
        rw [hsdef]
        push_cast
        rw [h1, htdcast, htcast]
        ring
      exact Nat.find_min hex hrlt ⟨hr, s, hsT, hsmod⟩
  -- d = 1
  have hdp : d * p ∣ p := by
    apply dvd_periodAt (⟨ℓ, hℓpos, hw⟩ : Cyclic E v)
    intro n hn
    obtain ⟨m, hm⟩ := periodAt_dvd_return hn
    have hmT : Walk E (m * p) v v := by
      rw [mul_comm, ← hm]; exact hn
    obtain ⟨k, hk⟩ := hdvd m hmT
    exact ⟨k, by rw [hm, hk]; ring⟩
  have hd1 : d = 1 := by
    have hle : d * p ≤ 1 * p := by
      have h := Nat.le_of_dvd hp hdp
      simpa using h
    have h := Nat.le_of_mul_le_mul_right hle hp
    omega
  rw [← hddef, hd1] at htdmod
  -- 相邻的两个缩放返回 Q 与 Q+1 = t_d + L'
  set Q := t_d + L' - 1 with hQdef
  have hPT : Walk E ((t_d + L') * p) v v := hTadd ht_d hL'T
  have hQdvd : L' ∣ Q := by
    apply (ZMod.natCast_eq_zero_iff Q L').mp
    have hPcast : ((t_d + L' : ℕ) : ZMod L') = 1 := by
      have hmod : t_d + L' ≡ 1 [MOD L'] :=
        (htdmod.add_right L').trans (Nat.add_mod_right 1 L')
      have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      simpa using h
    have hQ1 : ((Q : ℕ) : ZMod L') + 1 = 1 := by
      have hQP : Q + 1 = t_d + L' := by omega
      calc ((Q : ℕ) : ZMod L') + 1 = ((Q + 1 : ℕ) : ZMod L') := by push_cast; ring
        _ = ((t_d + L' : ℕ) : ZMod L') := by rw [hQP]
        _ = 1 := hPcast
    simpa using hQ1
  obtain ⟨k, hk⟩ := hQdvd
  have hQT : Walk E (Q * p) v v := by
    rw [hk, mul_comm L' k]
    exact hTmul hL'T k
  have hPeq : t_d + L' = Q + 1 := by omega
  refine ⟨Q ^ 2, fun m hm => ?_⟩
  by_cases hQ0 : Q = 0
  · have hP1 : t_d + L' = 1 := by omega
    have h := hTmul hPT m
    rwa [hP1, mul_one] at h
  · have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ0
    -- m = (m % Q)·(Q+1) + (m/Q - m%Q)·Q
    set a := m % Q with hadef
    set b := m / Q - a with hbdef
    have haQ : a < Q := Nat.mod_lt m hQpos
    have hmQ : Q ≤ m / Q := by
      rw [Nat.le_div_iff_mul_le hQpos]
      calc Q * Q = Q ^ 2 := by ring
        _ ≤ m := hm
    have hmeq : m = a * (t_d + L') + b * Q := by
      have hdiv : Q * (m / Q) + a = m := Nat.div_add_mod m Q
      have e1 : a * (t_d + L') = a * Q + a := by rw [hPeq]; ring
      have e2 : b * Q = (m / Q) * Q - a * Q := by
        rw [hbdef, Nat.sub_mul]
      have e3 : a * Q ≤ (m / Q) * Q :=
        Nat.mul_le_mul_right Q (le_trans (Nat.le_of_lt haQ) hmQ)
      have e4 : (m / Q) * Q = Q * (m / Q) := mul_comm _ _
      omega
    rw [hmeq]
    exact hTadd (hTmul hPT a) (hTmul hQT b)

end Rb
