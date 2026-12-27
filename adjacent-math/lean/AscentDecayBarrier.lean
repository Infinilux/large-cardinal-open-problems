import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

namespace SimultaneousPatterns

open Filter Real

theorem tail_attains_max (v : Nat → ℝ) (hpos : ∀ i, 0 < v i)
    (hsmall : ∀ x > 0, ∀ᶠ i in atTop, v i ≤ x) (n : Nat) :
    ∃ k ≥ n, ∀ j ≥ n, v j ≤ v k := by
  classical
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hsmall (v n) (hpos n))
  let S := (Finset.Icc n (max n m)).image v
  have hn : v n ∈ S := Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left ..⟩, rfl⟩
  have hS : S.Nonempty := ⟨v n, hn⟩
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
  have hnk := (Finset.mem_Icc.mp hk).1
  refine ⟨k,hnk,fun j hj => ?_⟩
  by_cases h : j ≤ max n m
  · rw [he]
    exact Finset.le_max' S _ (Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨hj,h⟩,rfl⟩)
  · have hmj : m ≤ j := by omega
    exact (hm j hmj).trans (he ▸ Finset.le_max' S _ hn)

noncomputable def tailArgmax (v : Nat → ℝ) (hpos : ∀ i, 0 < v i)
    (hsmall : ∀ x > 0, ∀ᶠ i in atTop, v i ≤ x) (n : Nat) : Nat :=
  Classical.choose (tail_attains_max v hpos hsmall n)

theorem tailArgmax_spec (v : Nat → ℝ) (hpos : ∀ i, 0 < v i)
    (hsmall : ∀ x > 0, ∀ᶠ i in atTop, v i ≤ x) (n : Nat) :
    let k := tailArgmax v hpos hsmall n
    k ≥ n ∧ ∀ j ≥ n, v j ≤ v k :=
  Classical.choose_spec (tail_attains_max v hpos hsmall n)

/-- Tail maxima cannot contract factorially if the sequence stays above
all fixed factorial-power rates of decay. This is the analytic obstruction
used in the elementary non-P-recursiveness route. -/
theorem no_factorial_tail_contraction
    (v : Nat → ℝ) (hpos : ∀ i, 0 < v i)
    (hsmall : ∀ x > 0, ∀ᶠ i in atTop, v i ≤ x)
    (hlarge : ∀ ε > (0:ℝ), ∀ᶠ i : Nat in atTop,
      Real.exp (-ε * (i:ℝ) * Real.log i) ≤ v i)
    (j : Nat) (C : ℝ) (hC : 0 < C) (N : Nat)
    (hc : ∀ n ≥ N,
      v (tailArgmax v hpos hsmall (n+j)) ≤ C/(n:ℝ)*v (tailArgmax v hpos hsmall n)) :
    False := by
  let M := fun n => v (tailArgmax v hpos hsmall n)
  have hMpos n : 0 < M n := hpos _
  have hvM n : v n ≤ M n := (tailArgmax_spec v hpos hsmall n).2 n le_rfl
  have hmono {n m : Nat} (h : n ≤ m) : M m ≤ M n :=
    (tailArgmax_spec v hpos hsmall n).2 _
      (h.trans (tailArgmax_spec v hpos hsmall m).1)
  have hiter n (hn : N ≤ n) (hn0 : 0 < n) (k : Nat) :
      M (n+k*j) ≤ (C/(n:ℝ))^k*M 0 := by
    induction k with
    | zero => simpa using hmono (Nat.zero_le n)
    | succ k ih =>
      have hx : n+k*j+j = n+(k+1)*j := by rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc]
      rw [← hx,pow_succ',mul_assoc]
      apply (hc _ (by omega)).trans
      apply mul_le_mul
      · gcongr; exact_mod_cast (Nat.le_add_right n (k*j))
      · exact ih
      · exact (hMpos _).le
      · positivity
  let ε := 1 / (4*((j:ℝ)+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have ht : Tendsto (fun n : Nat => n+n*j) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    exact Eventually.of_forall (fun n => by dsimp; omega)
  have hlow := ht.eventually (hlarge ε hε)
  have hlog : Tendsto (fun n : Nat => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let T := 4*(|Real.log C|+|Real.log (M 0)|+|Real.log ((j:ℝ)+1)|+1)
  have H := (hlog.eventually_gt_atTop T).and
    ((eventually_ge_atTop (max N 1)).and hlow)
  obtain ⟨n,hnL,hnN,hlo⟩ := H.exists
  have hn0 : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hnr1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hu := hiter n (by omega) hn0 n
  have ha : Real.exp (-ε * ((n+n*j:Nat):ℝ) * Real.log ((n+n*j:Nat):ℝ)) ≤
      (C/(n:ℝ))^n*M 0 := hlo.trans ((hvM _).trans hu)
  have hlogineq := Real.log_le_log (by positivity) ha
  rw [Real.log_exp, Real.log_mul (by positivity) (hMpos _).ne', Real.log_pow,
    Real.log_div hC.ne' hnr.ne'] at hlogineq
  have hnn : ((n+n*j:Nat):ℝ) = (n:ℝ)*((j:ℝ)+1) := by push_cast; ring
  rw [hnn, Real.log_mul hnr.ne' (by positivity)] at hlogineq
  have hcancel : ε * ((j:ℝ)+1) = 1/4 := by dsimp [ε]; field_simp
  have hleft : -ε * ((n:ℝ)*((j:ℝ)+1)) = -(n:ℝ)/4 := by
    calc
      _ = -(n:ℝ)*(ε*((j:ℝ)+1)) := by ring
      _ = _ := by rw [hcancel]; ring
  rw [hleft] at hlogineq
  have hM := le_abs_self (Real.log (M 0))
  have hres : Real.log (M 0) ≤ (n:ℝ)*|Real.log (M 0)| := by
    exact hM.trans (le_mul_of_one_le_left (abs_nonneg _) hnr1)
  have hlogC := le_abs_self (Real.log C)
  have hlogJ := le_abs_self (Real.log ((j:ℝ)+1))
  have hnn : (0:ℝ) ≤ |Real.log C| + |Real.log (M 0)| + |Real.log ((j:ℝ)+1)| := by positivity
  have hstrict : Real.log C + |Real.log (M 0)| + Real.log ((j:ℝ)+1)/4
      < 3/4 * Real.log (n:ℝ) := by
    dsimp [T] at hnL
    linarith [abs_nonneg (Real.log ((j:ℝ)+1))]
  have hm := mul_lt_mul_of_pos_left hstrict hnr
  nlinarith


/-- Local recurrence inequality with the usual separated coefficients:
lower indices have total size O(1/n), and later indices have total size at
most one half. The envelope argument converts it to tail contraction. -/
theorem no_separated_local_recurrence
    (v : Nat → ℝ) (hpos : ∀ i, 0 < v i)
    (hsmall : ∀ x > 0, ∀ᶠ i in atTop, v i ≤ x)
    (hlarge : ∀ ε > (0:ℝ), ∀ᶠ i : Nat in atTop,
      Real.exp (-ε * (i:ℝ) * Real.log i) ≤ v i)
    (j : Nat) (C : ℝ) (hC : 0<C) (N : Nat)
    (h : ∀ n ≥ N, ∀ u w : ℝ, 0 ≤ u → 0 ≤ w →
      (∀ i < j, v (n+i) ≤ u) → (∀ i > j, v (n+i) ≤ w) →
      v (n+j) ≤ C/(n:ℝ)*u + w/2) :
    False := by
  let arg := tailArgmax v hpos hsmall
  apply no_factorial_tail_contraction v hpos hsmall hlarge j (2*C) (by positivity) (max 1 N)
  intro n hn
  let m := arg (n+j)
  let b := m-j
  have hs := tailArgmax_spec v hpos hsmall (n+j)
  change n+j ≤ m ∧ ∀ i ≥ n+j, v i ≤ v m at hs
  have he : b+j = m := by dsimp [b]; omega
  have hb : n ≤ b := by dsimp [b]; omega
  have hbn : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hnn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlu (i : Nat) (hi : i < j) : v (b+i) ≤ v (arg n) :=
    (tailArgmax_spec v hpos hsmall n).2 _ (by omega)
  have hlw (i : Nat) (hi : j < i) : v (b+i) ≤ v m := hs.2 _ (by omega)
  have hi := h b (by omega) (v (arg n)) (v m) (hpos _).le (hpos _).le hlu hlw
  rw [he] at hi
  have hfrac : C/(b:ℝ) ≤ C/(n:ℝ) := by
    gcongr
  have hbound := mul_le_mul_of_nonneg_right hfrac (hpos (arg n)).le
  change v m ≤ (2*C)/(n:ℝ)*v (arg n)
  rw [mul_div_assoc]
  linarith


open scoped BigOperators

/-- A positive, superexponentially small but subfactorially large sequence
cannot satisfy a recurrence whose normalized coefficients have the degree
profile of a polynomial recurrence. -/
theorem no_ratio_recurrence
    (b : Nat → ℝ) (hpos : ∀ i, 0 < b i)
    (hsmall : ∀ A ≥ (1:ℝ), ∀ x > 0, ∀ᶠ i in atTop, b i*A^i ≤ x)
    (hlarge : ∀ ε > (0:ℝ), ∀ᶠ i : Nat in atTop,
      Real.exp (-ε * (i:ℝ) * Real.log i) ≤ b i)
    (k j : Nat) (hjk : j ≤ k) (K : ℝ) (hK : 0<K)
    (c : Nat → Nat → ℝ)
    (h : ∀ᶠ n : Nat in atTop, (∀ i ≤ k, 0 ≤ c n i) ∧
      (∀ i < j, c n i ≤ K/(n:ℝ)) ∧
      (∀ i ≤ k, j < i → c n i ≤ K) ∧
      b (n+j) ≤ ∑ i ∈ (Finset.range (k+1)).erase j, c n i * b (n+i)) :
    False := by
  let A : ℝ := 2*((k:ℝ)+1)*K + 1
  have hA : 1 ≤ A := by dsimp [A]; have := mul_nonneg (by positivity : 0 ≤ (2:ℝ)*((k:ℝ)+1)) hK.le; linarith
  have hAp : 0 < A := by linarith
  let v := fun i => b i*A^i
  have hv i : 0 < v i := mul_pos (hpos i) (pow_pos hAp _)
  have hlv (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i : Nat in atTop, Real.exp (-ε * (i:ℝ) * Real.log i) ≤ v i :=
    (hlarge ε he).mono (fun i hi => hi.trans (le_mul_of_one_le_right (hpos i).le (one_le_pow₀ hA)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let S := (Finset.range (k+1)).erase j
  let C := ((k:ℝ)+1)*K*A^k
  have hC : 0 < C := by dsimp [C]; positivity
  apply no_separated_local_recurrence v hv (hsmall A hA) hlv j C hC (max 1 N)
  intro n hn u w hu hw hbu hbw
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨hcn,hcr,hcl,hrec⟩ := hN n (by omega)
  have hrec' := mul_le_mul_of_nonneg_right hrec (pow_nonneg hAp.le (n+j))
  rw [Finset.sum_mul] at hrec'
  have hterm (i : Nat) (hi : i ∈ S) :
      c n i * b (n+i) * A^(n+j) ≤ (K/(n:ℝ)*A^k)*u + (K/A)*w := by
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hik : i ≤ k := by have := Finset.mem_range.mp (Finset.mem_erase.mp hi).2; omega
    have hci := hcn i hik
    have hbi := hpos (n+i)
    by_cases hlt : i < j
    · have hpow : A^(n+j) ≤ A^(n+i)*A^k := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hA (by omega)
      calc
        _ ≤ c n i * b (n+i) * (A^(n+i)*A^k) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hci hbi.le)
        _ = c n i * A^k * v (n+i) := by dsimp [v]; ring
        _ ≤ (K/(n:ℝ)*A^k)*u :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hcr i hlt) (by positivity))
            (hbu i hlt) (hv _).le (by positivity)
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have hil : j < i := by omega
      have hpow : A^(n+j) ≤ A^(n+i)/A := by
        apply (le_div_iff₀ hAp).mpr
        rw [← pow_succ]
        exact pow_le_pow_right₀ hA (by omega)
      calc
        _ ≤ c n i * b (n+i) * (A^(n+i)/A) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hci hbi.le)
        _ = (c n i / A) * v (n+i) := by dsimp [v]; ring
        _ ≤ (K/A)*w := mul_le_mul (div_le_div_of_nonneg_right (hcl i hik hil) hAp.le)
            (hbw i hil) (hv _).le (by positivity)
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hcard : (S.card:ℝ) ≤ (k:ℝ)+1 := by
    have hs := Finset.card_le_card (Finset.erase_subset j (Finset.range (k+1)))
    rw [Finset.card_range] at hs
    exact_mod_cast hs
  have hsum : v (n+j) ≤ (((k:ℝ)+1)*((K/(n:ℝ)*A^k)*u+(K/A)*w)) := by
    apply hrec'.trans
    apply (Finset.sum_le_sum hterm).trans
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hhalf : ((k:ℝ)+1)*(K/A) ≤ 1/2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hAp).mpr
    dsimp [A]
    nlinarith
  have hf : ((k:ℝ)+1)*((K/(n:ℝ)*A^k)*u+(K/A)*w) =
      C/(n:ℝ)*u + (((k:ℝ)+1)*(K/A))*w := by dsimp [C]; ring
  rw [hf] at hsum
  have hh := mul_le_mul_of_nonneg_right hhalf hw
  nlinarith

end SimultaneousPatterns
