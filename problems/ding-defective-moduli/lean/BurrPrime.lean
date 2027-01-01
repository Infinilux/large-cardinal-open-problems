/-
Burr 分类素数情形：素数 p 非缺陷（R_p = univ）⇒ p ∈ {2,3,5,7}。

路线（自证，不引用 Burr）：
1. 矩阵 !![1,5;1,1] = 1+S（S²=5）作 Frobenius，得
   F_p ≡ 5^{(p-1)/2}、L_p := F_{p-1}+F_{p+1} ≡ 1 (mod p)。
2. 若 5^{(p-1)/2}=1，则 F_{p-1}=0、F_p=1，周期 ∣ p-1，
   但完整 ⇒ 周期 ≥ p，矛盾。
3. 若 =-1，则 F_{p+1}=0、F_p=-1，移位 p+1 取负、反射
   F_{p+1-t}=(-1)^t F_t，故像 ⊆ {0} ∪ {±F_i : 2≤i≤h}，h=(p+1)/2
   （F_1=F_2 已并入 i=2）。
   - p≡1 (mod 4)：h 奇，F_h=0，像 ⊆ {0}∪{±F_i:2≤i≤h-1}，
     至多 p-2 个元，矛盾。
   - p≡3 (mod 4)：h 偶，像恰 p 个元 ⇒ ±F_i（2≤i≤h）取遍非零剩余；
     平方和 ∑_{x∈ZMod p} x²=0 给出 4F_{h-1}²=2，
     不变量给出 -5F_{h-1}²=1，于是 14=0，p∣14，结合 p>7 矛盾。
-/
import DdCommon
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic

namespace DingDefective

open Finset Matrix

/-- Lucas 型量 L_n = F_{n-1}+F_{n+1}（在 ZMod p 中）。 -/
def dd_lucas (p n : ℕ) : ZMod p :=
  (Nat.fib (n - 1) : ZMod p) + (Nat.fib (n + 1) : ZMod p)

/-- 矩阵幂公式：!![1,5;1,1]^{m+1} 的元由 L_{m+1}、F_{m+1} 给出。 -/
lemma dd_matrix_pow (p m : ℕ) :
    (!![1, 5; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ (m + 1)
      = !![(2 : ZMod p) ^ m * dd_lucas p (m + 1),
            5 * ((2 : ZMod p) ^ m * (Nat.fib (m + 1) : ZMod p));
           (2 : ZMod p) ^ m * (Nat.fib (m + 1) : ZMod p),
           (2 : ZMod p) ^ m * dd_lucas p (m + 1)] := by
  induction m with
  | zero =>
    simp [dd_lucas]
  | succ m ih =>
    have hf2 : (Nat.fib (m + 2) : ZMod p)
        = (Nat.fib (m + 1) : ZMod p) + (Nat.fib m : ZMod p) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have hf3 : (Nat.fib (m + 3) : ZMod p)
        = (Nat.fib (m + 2) : ZMod p) + (Nat.fib (m + 1) : ZMod p) := by
      have h := Nat.fib_add_two (n := m + 1)
      rw [show m + 1 + 2 = m + 3 by omega] at h
      rw [h]; push_cast; ring
    rw [pow_succ', ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, dd_lucas, pow_succ] <;>
      simp only [show m + 1 + 1 = m + 2 by omega,
        show m + 1 + 1 + 1 = m + 3 by omega, hf3, hf2] <;> ring

/-- 素数 p>2 时 F_p ≡ 5^{(p-1)/2}、L_p ≡ 1 (mod p)。 -/
lemma dd_fib_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (Nat.fib p : ZMod p) = (5 : ZMod p) ^ ((p - 1) / 2)
      ∧ dd_lucas p p = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := by
    have hodd : Odd p := hp.odd_of_ne_two hp2
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have hk1 : 1 ≤ k := by
    have := hp.two_le; omega
  set S : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 5; 1, 0] with hS
  set A : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 5; 1, 1] with hA
  have hAeq : A = 1 + S := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hA, hS]
  have hS2 : S ^ 2 = (5 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hS, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hSp : S ^ p = (5 : ZMod p) ^ k • S := by
    rw [congrArg (fun n => S ^ n) hk, pow_succ, pow_mul, hS2]
    rw [smul_pow, one_pow, smul_mul_assoc, one_mul]
  have hAp : A ^ p = 1 + (5 : ZMod p) ^ k • S := by
    rw [hAeq, add_pow_char_of_commute p (Commute.one_left S), one_pow, hSp]
  -- 与矩阵幂公式比较 (1,0)、(0,0) 元；2^{p-1}=1
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [Ne, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_cast,
      ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hge := hp.two_le
    interval_cases p <;> norm_num at hp2
  have h2pow : (2 : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one h2ne
  have hpow_eq : A ^ p
      = !![(2 : ZMod p) ^ (p - 1) * dd_lucas p p,
            5 * ((2 : ZMod p) ^ (p - 1) * (Nat.fib p : ZMod p));
           (2 : ZMod p) ^ (p - 1) * (Nat.fib p : ZMod p),
           (2 : ZMod p) ^ (p - 1) * dd_lucas p p] := by
    have h := dd_matrix_pow p (p - 1)
    rwa [show p - 1 + 1 = p by have := hp.two_le; omega] at h
  have h10 := congrFun (congrFun (hAp.symm.trans hpow_eq) 1) 0
  have h00 := congrFun (congrFun (hAp.symm.trans hpow_eq) 0) 0
  simp [hS, h2pow] at h10 h00
  constructor
  · rw [← h10]; congr 1; omega
  · exact h00.symm


/-- 完整 ⇒ 周期 ≥ p：像由一个周期内的值覆盖。 -/
lemma dd_le_period_of_complete {p : ℕ} (hp : 2 ≤ p) (hc : dd_complete p) :
    p ≤ dd_period p := by
  haveI : NeZero p := ⟨by omega⟩
  have hπpos := dd_period_pos hp
  have hred : ∀ q r, (Nat.fib (r + q * dd_period p) : ZMod p)
      = (Nat.fib r : ZMod p) := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + (q + 1) * dd_period p = (r + q * dd_period p) + dd_period p by ring,
        dd_fib_add_period hp, ih]
  have hsub : (Finset.univ : Finset (ZMod p))
      ⊆ (Finset.range (dd_period p)).image (fun j => (Nat.fib j : ZMod p)) := by
    intro x _
    have hx : x ∈ R p := by
      rw [hc]; exact Set.mem_univ x
    obtain ⟨j, rfl⟩ := hx
    refine Finset.mem_image.mpr ⟨j % dd_period p,
      Finset.mem_range.mpr (Nat.mod_lt _ hπpos), ?_⟩
    have hj : j = j % dd_period p + (j / dd_period p) * dd_period p := by
      rw [mul_comm]; exact (Nat.mod_add_div j (dd_period p)).symm
    conv_rhs => rw [hj]
    exact (hred _ _).symm
  calc p = (Finset.univ : Finset (ZMod p)).card := by
        rw [Finset.card_univ, ZMod.card p]
    _ ≤ ((Finset.range (dd_period p)).image
          (fun j => (Nat.fib j : ZMod p))).card := Finset.card_le_card hsub
    _ ≤ dd_period p := by
        refine le_trans Finset.card_image_le ?_
        rw [Finset.card_range]

/-- {±F_i : 2 ≤ i ≤ H}（i=1 与 i=2 同值，故从 2 起）。 -/
def dd_pairImage (p H : ℕ) : Finset (ZMod p) :=
  (Finset.Icc 2 H ×ˢ Finset.univ).image
    (fun q : ℕ × Bool => if q.2 then -(Nat.fib q.1 : ZMod p)
      else (Nat.fib q.1 : ZMod p))

lemma dd_mem_pairImage {p H i : ℕ} (hi2 : 2 ≤ i) (hiH : i ≤ H) (b : Bool) :
    (if b then -(Nat.fib i : ZMod p) else (Nat.fib i : ZMod p))
      ∈ dd_pairImage p H := by
  unfold dd_pairImage
  refine Finset.mem_image.mpr ⟨(i, b), ?_, rfl⟩
  simp [Finset.mem_Icc, hi2, hiH]

lemma dd_pairImage_card_le (p H : ℕ) :
    (dd_pairImage p H).card ≤ 2 * (H - 1) := by
  unfold dd_pairImage
  refine le_trans Finset.card_image_le ?_
  rw [Finset.card_product, Nat.card_Icc, Finset.card_univ]
  simp
  omega


/-- 反射公式：F_{p+1}=0、F_p=-1 时 F_{p+1-t}=(-1)^t F_t（t≤p+1）。 -/
lemma dd_fib_reflect {p : ℕ}
    (hFp : (Nat.fib p : ZMod p) = -1) (hFp1 : (Nat.fib (p + 1) : ZMod p) = 0)
    (t : ℕ) : t ≤ p + 1 →
    (Nat.fib (p + 1 - t) : ZMod p) = (-1 : ZMod p) ^ t * (Nat.fib t : ZMod p) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    rcases t with _ | _ | t
    · simp [hFp1]
    · simp [show p + 1 - 1 = p by omega, hFp]
    · have ih1 := ih t (by omega) (by omega)
      have ih2 := ih (t + 1) (by omega) (by omega)
      rw [show p + 1 - (t + 1) = p - t by omega, pow_succ] at ih2
      have hrec := congrArg (fun n : ℕ => (n : ZMod p))
        (Nat.fib_add_two (n := p - 1 - t))
      push_cast at hrec
      rw [show p - 1 - t + 2 = p + 1 - t by omega,
        show p - 1 - t + 1 = p - t by omega] at hrec
      have hf : (Nat.fib (t + 2) : ZMod p)
          = (Nat.fib t : ZMod p) + (Nat.fib (t + 1) : ZMod p) := by
        rw [Nat.fib_add_two]; push_cast; ring
      rw [show p + 1 - (t + 2) = p - 1 - t by omega, hf,
        show (-1 : ZMod p) ^ (t + 2) = (-1 : ZMod p) ^ t by
          rw [pow_add]; norm_num]
      linear_combination ih1 - hrec - ih2

/-- F_{p+1}=0、F_p=-1 时像 ⊆ {0} ∪ {±F_i : 2≤i≤h}，h=(p+1)/2。 -/
lemma dd_fib_mem_insert_pair {p h : ℕ} (hp : 2 ≤ p)
    (hFp : (Nat.fib p : ZMod p) = -1) (hFp1 : (Nat.fib (p + 1) : ZMod p) = 0)
    (hh : 2 * h = p + 1) (hh2 : 2 ≤ h) (j : ℕ) :
    (Nat.fib j : ZMod p) ∈ insert 0 (dd_pairImage p h) := by
  have hshift : ∀ t, (Nat.fib (t + (p + 1)) : ZMod p)
      = -(Nat.fib t : ZMod p) := by
    intro t
    rw [add_comm t (p + 1), dd_fib_shift p (n := p + 1) (by omega) t,
      show p + 1 - 1 = p by omega, hFp1, hFp]
    ring
  have hreflect : ∀ t ≤ p + 1, (Nat.fib (p + 1 - t) : ZMod p)
      = (-1 : ZMod p) ^ t * (Nat.fib t : ZMod p) :=
    fun t ht => dd_fib_reflect hFp hFp1 t ht
  have hcore : ∀ r ≤ p + 1, (Nat.fib r : ZMod p)
      ∈ insert 0 (dd_pairImage p h) := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · by_cases hrh : r ≤ h
      · by_cases hr1 : r = 1
        · subst hr1
          have hmem := dd_mem_pairImage (p := p) (H := h) le_rfl hh2 false
          simp only [Bool.false_eq_true, if_false] at hmem
          rw [Finset.mem_insert]
          right
          simpa using hmem
        · rw [Finset.mem_insert]
          right
          have hmem := dd_mem_pairImage (p := p) (H := h) (by omega) hrh false
          simpa using hmem
      · set t := p + 1 - r with ht
        have htlt : t < h := by omega
        have hval : (Nat.fib r : ZMod p)
            = (-1 : ZMod p) ^ t * (Nat.fib t : ZMod p) := by
          have h := hreflect t (by omega)
          rwa [show p + 1 - t = r by omega] at h
        rcases Nat.eq_zero_or_pos t with ht0 | htpos
        · rw [hval, ht0]; simp
        · by_cases ht1 : t = 1
          · rw [ht1] at hval
            rw [hval]
            have hmem := dd_mem_pairImage (p := p) (H := h) le_rfl hh2 true
            simp only [if_true] at hmem
            rw [Finset.mem_insert]
            right
            simpa using hmem
          · rcases Nat.even_or_odd t with hev | hodd
            · rw [hval, show (-1 : ZMod p) ^ t = 1 by
                have h1 := hev.neg_pow (a := (1 : ZMod p)); simpa using h1,
              one_mul, Finset.mem_insert]
              right
              have hmem := dd_mem_pairImage (p := p) (H := h) (i := t)
                (by omega) (by omega) false
              simpa using hmem
            · rw [hval, show (-1 : ZMod p) ^ t = -1 by
                have h1 := hodd.neg_pow (a := (1 : ZMod p)); simpa using h1,
              Finset.mem_insert]
              right
              have hmem := dd_mem_pairImage (p := p) (H := h) (i := t)
                (by omega) (by omega) true
              simpa using hmem
  have hneg : ∀ x : ZMod p, x ∈ insert 0 (dd_pairImage p h)
      → -x ∈ insert 0 (dd_pairImage p h) := by
    intro x hx
    rw [Finset.mem_insert] at hx ⊢
    rcases hx with rfl | hx
    · simp
    · right
      obtain ⟨⟨i, b⟩, hi, rfl⟩ := Finset.mem_image.mp
        (show x ∈ (Finset.Icc 2 h ×ˢ Finset.univ).image
          (fun q : ℕ × Bool => if q.2 then -(Nat.fib q.1 : ZMod p)
            else (Nat.fib q.1 : ZMod p)) from hx)
      rw [Finset.mem_product, Finset.mem_Icc] at hi
      have hmem := dd_mem_pairImage (p := p) (H := h) hi.1.1 hi.1.2 (!b)
      cases b <;> simpa using hmem
  have hper : ∀ s, (Nat.fib (s + 2 * (p + 1)) : ZMod p)
      = (Nat.fib s : ZMod p) := by
    intro s
    rw [show s + 2 * (p + 1) = (s + (p + 1)) + (p + 1) by ring,
      hshift, hshift, neg_neg]
  have hred : ∀ q r, (Nat.fib (r + q * (2 * (p + 1))) : ZMod p)
      = (Nat.fib r : ZMod p) := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + (q + 1) * (2 * (p + 1))
          = (r + q * (2 * (p + 1))) + 2 * (p + 1) by ring, hper, ih]
  set N := 2 * (p + 1) with hN
  have hNpos : 0 < N := by omega
  have hj : (Nat.fib j : ZMod p) = (Nat.fib (j % N) : ZMod p) := by
    conv_lhs => rw [show j = j % N + (j / N) * N by
      rw [mul_comm]; exact (Nat.mod_add_div j N).symm]
    exact hred _ _
  rw [hj]
  by_cases hr : j % N ≤ p + 1
  · exact hcore _ hr
  · have hrlt : j % N < N := Nat.mod_lt _ hNpos
    set s := j % N - (p + 1) with hs
    have hval : (Nat.fib (j % N) : ZMod p) = -(Nat.fib s : ZMod p) := by
      conv_lhs => rw [show j % N = s + (p + 1) by omega]
      exact hshift s
    rw [hval]
    exact hneg _ (hcore s (by omega))


/-- p 素数且 p ∤ n 时 (n : ZMod p) ≠ 0。 -/
lemma dd_natCast_ne_zero {p n : ℕ} (h : ¬ p ∣ n) : (n : ZMod p) ≠ 0 := by
  rwa [Ne, ZMod.natCast_eq_zero_iff]

/-- p>3 素数时 ∑_{x∈ZMod p} x² = 0（乘 2 置换）。 -/
lemma dd_sum_sq_eq_zero {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 < p) :
    ∑ x : ZMod p, x ^ 2 = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    have h := dd_natCast_ne_zero (p := p) (n := 2) (by
      intro hdvd
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega)
    exact_mod_cast h
  have h3ne : (3 : ZMod p) ≠ 0 := by
    have h := dd_natCast_ne_zero (p := p) (n := 3) (by
      intro hdvd
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega)
    exact_mod_cast h
  have hbij : Function.Bijective (fun x : ZMod p => 2 * x) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun x => (2 : ZMod p)⁻¹ * x, fun x => ?_, fun x => ?_⟩ <;>
      simp [← mul_assoc, inv_mul_cancel₀ h2ne, mul_inv_cancel₀ h2ne]
  have h1 : ∑ x : ZMod p, (2 * x) ^ 2 = ∑ x : ZMod p, x ^ 2 :=
    hbij.sum_comp (fun x => x ^ 2)
  have h2 : ∑ x : ZMod p, (2 * x) ^ 2 = 4 * ∑ x : ZMod p, x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h3 : (3 : ZMod p) * (∑ x : ZMod p, x ^ 2) = 0 := by
    linear_combination h1 - h2
  exact (mul_eq_zero.mp h3).resolve_left h3ne

/-- ∑_{i=1}^h F_i² = F_h F_{h+1}（ZMod p 中）。 -/
lemma dd_sum_fib_sq (p h : ℕ) :
    ∑ i ∈ Finset.Icc 1 h, (Nat.fib i : ZMod p) ^ 2
      = (Nat.fib h : ZMod p) * (Nat.fib (h + 1) : ZMod p) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hf : (Nat.fib (h + 2) : ZMod p)
        = (Nat.fib (h + 1) : ZMod p) + (Nat.fib h : ZMod p) := by
      rw [Nat.fib_add_two]; push_cast; ring
    rw [show h + 1 + 1 = h + 2 by omega, hf]
    ring


/-- **Burr 分类素数情形**：素数 p 非缺陷 ⇒ p ∈ {2,3,5,7}。 -/
theorem dd_prime_complete {p : ℕ} (hp : p.Prime) (hc : dd_complete p) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  by_cases hp7 : p ≤ 7
  · have hge := hp.two_le
    interval_cases p <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr rfl))
      | exact absurd hp (by decide)
  · exfalso
    have hp2le : 2 ≤ p := hp.two_le
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : NeZero p := ⟨by omega⟩
    have hodd : p % 2 = 1 := by
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
      omega
    have h2ne : (2 : ZMod p) ≠ 0 := by
      have h := dd_natCast_ne_zero (p := p) (n := 2) (by
        intro hdvd; have := Nat.le_of_dvd (by norm_num) hdvd; omega)
      exact_mod_cast h
    have h5ne : (5 : ZMod p) ≠ 0 := by
      have h := dd_natCast_ne_zero (p := p) (n := 5) (by
        intro hdvd; have := Nat.le_of_dvd (by norm_num) hdvd; omega)
      exact_mod_cast h
    have hle_period : p ≤ dd_period p := dd_le_period_of_complete hp2le hc
    obtain ⟨hFp_e, hL⟩ := dd_fib_prime hp (by omega)
    -- e = 5^{(p-1)/2} = ±1
    set e : ZMod p := (5 : ZMod p) ^ ((p - 1) / 2) with he_def
    have he2 : e ^ 2 = 1 := by
      rw [he_def, ← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one h5ne
    have he : e = 1 ∨ e = -1 := sq_eq_one_iff.mp he2
    have hL' : (Nat.fib (p - 1) : ZMod p) + (Nat.fib (p + 1) : ZMod p) = 1 := hL
    have hFrec : (Nat.fib (p + 1) : ZMod p)
        = (Nat.fib p : ZMod p) + (Nat.fib (p - 1) : ZMod p) := by
      have h := congrArg (fun n : ℕ => (n : ZMod p))
        (Nat.fib_add_two (n := p - 1))
      push_cast at h
      rw [show p - 1 + 2 = p + 1 by omega,
        show p - 1 + 1 = p by omega] at h
      linear_combination h
    rcases he with he1 | he1
    · -- e=1：周期 ∣ p-1，与周期 ≥ p 矛盾
      have hFp : (Nat.fib p : ZMod p) = 1 := by rw [hFp_e]; exact he1
      rw [hFp] at hFrec
      have hFpm1 : (Nat.fib (p - 1) : ZMod p) = 0 := by
        have h2 : (2 : ZMod p) * (Nat.fib (p - 1) : ZMod p) = 0 := by
          linear_combination hL' - hFrec
        exact (mul_eq_zero.mp h2).resolve_left h2ne
      have hdvd : dd_period p ∣ p - 1 := by
        apply dd_period_dvd hp2le
        refine ⟨hFpm1, ?_⟩
        rwa [show p - 1 + 1 = p by omega]
      have hle : dd_period p ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
      omega
    · -- e=-1：F_p=-1，F_{p-1}=1，F_{p+1}=0
      have hFp : (Nat.fib p : ZMod p) = -1 := by rw [hFp_e]; exact he1
      rw [hFp] at hFrec
      have hFpm1 : (Nat.fib (p - 1) : ZMod p) = 1 := by
        have h2 : (2 : ZMod p) * (Nat.fib (p - 1) : ZMod p) = 2 * 1 := by
          linear_combination hL' - hFrec
        exact mul_left_cancel₀ h2ne h2
      have hFp1 : (Nat.fib (p + 1) : ZMod p) = 0 := by
        rw [hFrec, hFpm1]; norm_num
      set h : ℕ := (p + 1) / 2 with hh_def
      have hh : 2 * h = p + 1 := by omega
      have hh2 : 2 ≤ h := by omega
      have hsub : (Finset.univ : Finset (ZMod p))
          ⊆ insert 0 (dd_pairImage p h) := by
        intro x _
        have hx : x ∈ R p := by
          rw [hc]; exact Set.mem_univ x
        obtain ⟨j, rfl⟩ := hx
        exact dd_fib_mem_insert_pair hp2le hFp hFp1 hh hh2 j
      have hcard_le : p ≤ (insert 0 (dd_pairImage p h)).card := by
        calc p = (Finset.univ : Finset (ZMod p)).card := by
              rw [Finset.card_univ, ZMod.card p]
          _ ≤ (insert 0 (dd_pairImage p h)).card :=
              Finset.card_le_card hsub
      have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod4 with hmod4 | hmod4
      · -- p≡1 (mod 4)：h 奇，F_h=0，像至多 p-2 元
        have hodd_h : Odd h := by rw [Nat.odd_iff]; omega
        have hFh : (Nat.fib h : ZMod p) = 0 := by
          have h1 := dd_fib_reflect hFp hFp1 h (by omega)
          rw [show p + 1 - h = h by omega,
            show (-1 : ZMod p) ^ h = -1 by
              have h2 := hodd_h.neg_pow (a := (1 : ZMod p)); simpa using h2]
            at h1
          have h2 : (2 : ZMod p) * (Nat.fib h : ZMod p) = 0 := by
            linear_combination h1
          exact (mul_eq_zero.mp h2).resolve_left h2ne
        have hsub2 : insert 0 (dd_pairImage p h)
            ⊆ insert 0 (dd_pairImage p (h - 1)) := by
          intro x hx
          rw [Finset.mem_insert] at hx ⊢
          rcases hx with rfl | hx
          · exact Or.inl rfl
          · obtain ⟨⟨i, b⟩, hi, rfl⟩ := Finset.mem_image.mp
              (show x ∈ (Finset.Icc 2 h ×ˢ Finset.univ).image
                (fun q : ℕ × Bool => if q.2 then -(Nat.fib q.1 : ZMod p)
                  else (Nat.fib q.1 : ZMod p)) from hx)
            rw [Finset.mem_product, Finset.mem_Icc] at hi
            by_cases hih : i = h
            · subst hih
              left
              cases b <;> simp [hFh]
            · right
              exact dd_mem_pairImage hi.1.1 (by omega) b
        have hcard2 : (insert 0 (dd_pairImage p (h - 1))).card ≤ p - 2 := by
          refine le_trans (Finset.card_insert_le (a := (0 : ZMod p))
            (s := dd_pairImage p (h - 1))) ?_
          have h3 := dd_pairImage_card_le p (h - 1)
          omega
        have := le_trans hcard_le (Finset.card_le_card hsub2)
        omega
      · -- p≡3 (mod 4)：h 偶，±F_i（2≤i≤h）取遍非零剩余，平方和论证
        have heven_h : Even h := by rw [Nat.even_iff]; omega
        have hTle := dd_pairImage_card_le p h
        have hcardT : (dd_pairImage p h).card = 2 * (h - 1) := by
          have h1 := Finset.card_insert_le (a := (0 : ZMod p))
            (s := dd_pairImage p h)
          omega
        have h0not : (0 : ZMod p) ∉ dd_pairImage p h := by
          intro h0
          rw [Finset.insert_eq_of_mem h0] at hcard_le
          omega
        have hSeq : insert 0 (dd_pairImage p h) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem h0not, hcardT, ZMod.card p]
          omega
        -- 平方和：∑_univ = ∑_{pairImage} = 2∑_{i=2}^h F_i²
        have hsumT : ∑ x ∈ dd_pairImage p h, x ^ 2
            = 2 * ∑ i ∈ Finset.Icc 2 h, (Nat.fib i : ZMod p) ^ 2 := by
          have hinj : Set.InjOn
              (fun q : ℕ × Bool => if q.2 then -(Nat.fib q.1 : ZMod p)
                else (Nat.fib q.1 : ZMod p))
              ↑(Finset.Icc 2 h ×ˢ (Finset.univ : Finset Bool)) := by
            apply Finset.injOn_of_card_image_eq
            show (dd_pairImage p h).card
              = (Finset.Icc 2 h ×ˢ (Finset.univ : Finset Bool)).card
            rw [hcardT, Finset.card_product, Nat.card_Icc, Finset.card_univ]
            simp
            omega
          unfold dd_pairImage
          rw [Finset.sum_image hinj, Finset.sum_product]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [sq]
        have hsum0 : (2 : ZMod p)
            * ∑ i ∈ Finset.Icc 2 h, (Nat.fib i : ZMod p) ^ 2 = 0 := by
          have h1 : ∑ x : ZMod p, x ^ 2
              = ∑ x ∈ dd_pairImage p h, x ^ 2 := by
            conv_lhs => rw [← hSeq]
            rw [Finset.sum_insert h0not]
            simp
          rw [dd_sum_sq_eq_zero hp (by omega), hsumT] at h1
          exact h1.symm
        -- ∑_{i=2}^h = F_h F_{h+1} - 1
        have hsumIcc : ∑ i ∈ Finset.Icc 2 h, (Nat.fib i : ZMod p) ^ 2
            = (Nat.fib h : ZMod p) * (Nat.fib (h + 1) : ZMod p) - 1 := by
          have h1 : Finset.Icc 1 h = insert 1 (Finset.Icc 2 h) := by
            ext i
            simp [Finset.mem_Icc]
            omega
          have h2 := dd_sum_fib_sq p h
          rw [h1, Finset.sum_insert (by simp)] at h2
          simp at h2
          linear_combination h2
        -- h 处关系：a=F_{h-1}，F_{h+1}=-a，F_h=-2a，-5a²=1
        set a : ZMod p := (Nat.fib (h - 1) : ZMod p) with ha_def
        have hFh1 : (Nat.fib (h + 1) : ZMod p) = -a := by
          have h1 := dd_fib_reflect hFp hFp1 (h - 1) (by omega)
          rw [show p + 1 - (h - 1) = h + 1 by omega,
            show (-1 : ZMod p) ^ (h - 1) = -1 by
              have hodd' : Odd (h - 1) := by
                obtain ⟨k, hk⟩ := heven_h
                exact ⟨k - 1, by omega⟩
              have h2 := hodd'.neg_pow (a := (1 : ZMod p)); simpa using h2]
            at h1
          rw [h1, ha_def]; ring
        have hFh : (Nat.fib h : ZMod p) = -2 * a := by
          have hrec : (Nat.fib (h + 1) : ZMod p)
              = (Nat.fib h : ZMod p) + a := by
            have h1 := congrArg (fun n : ℕ => (n : ZMod p))
              (Nat.fib_add_two (n := h - 1))
            push_cast at h1
            rw [show h - 1 + 2 = h + 1 by omega,
              show h - 1 + 1 = h by omega] at h1
            rw [ha_def]
            linear_combination h1
          rw [hFh1] at hrec
          linear_combination -hrec
        have hinv : -5 * a ^ 2 = 1 := by
          rw [ha_def]
          have h1 := dd_invariant p (h - 1)
          rw [show h - 1 + 1 = h by omega, hFh,
            show (-1 : ZMod p) ^ h = 1 by
              have h2 := heven_h.neg_pow (a := (1 : ZMod p)); simpa using h2]
            at h1
          linear_combination h1
        have hsum2 : 4 * a ^ 2 - 2 = 0 := by
          rw [hsumIcc, hFh, hFh1] at hsum0
          linear_combination hsum0
        have h14 : (14 : ZMod p) = 0 := by
          linear_combination -5 * hsum2 - 4 * hinv
        have hdvd : p ∣ 14 := by
          have h1 : ((14 : ℕ) : ZMod p) = 0 := by exact_mod_cast h14
          exact (ZMod.natCast_eq_zero_iff 14 p).mp h1
        have hle14 : p ≤ 14 := Nat.le_of_dvd (by norm_num) hdvd
        interval_cases p <;> first | exact absurd hp (by decide) | exact absurd hmod4 (by decide) | exact absurd hdvd (by decide)

end DingDefective
