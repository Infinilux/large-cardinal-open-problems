/-
整题覆盖（第一篇）：无穷二进制流表示的实数及数字一致性的定量界。仓库已有，本次迁移核对。
-/

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace FixedConfidence

def bitReal (b : Bool) : ℝ := if b then 1 else 0

theorem bitReal_nonneg (b : Bool) : 0≤bitReal b := by cases b <;> norm_num [bitReal]
theorem bitReal_le_one (b : Bool) : bitReal b≤1 := by cases b <;> norm_num [bitReal]
@[simp] theorem bitReal_true : bitReal true = 1 := rfl
@[simp] theorem bitReal_false : bitReal false = 0 := rfl
@[simp] theorem bitReal_compl (b : Bool) : bitReal (!b) = 1-bitReal b := by cases b <;> norm_num [bitReal]

private theorem pow_half_summable : Summable (fun n : Nat => (1/2:ℝ)^n) :=
  summable_geometric_of_norm_lt_one (by norm_num)

private theorem digit_weight_summable : Summable (fun n : Nat => (1/2:ℝ)^(n+1)) := by
  simpa [pow_succ] using pow_half_summable.mul_right (1/2:ℝ)

private theorem weight_sum : (∑' n : Nat, (1/2:ℝ)^(n+1)) = 1 := by
  simp only [pow_succ]
  rw [pow_half_summable.tsum_mul_right, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)]
  norm_num

noncomputable def val (b : Nat → Bool) (s : Nat) : ℝ :=
  ∑' n : Nat, bitReal (b (s+n))*(1/2:ℝ)^(n+1)

private theorem val_summable (b : Nat → Bool) (s : Nat) :
    Summable (fun n : Nat => bitReal (b (s+n))*(1/2:ℝ)^(n+1)) :=
  Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (bitReal_nonneg _) (by positivity))
    (fun n => by
      calc
        _ ≤ 1*(1/2:ℝ)^(n+1) := mul_le_mul_of_nonneg_right (bitReal_le_one _) (by positivity)
        _ = _ := one_mul _)
    digit_weight_summable

theorem val_nonneg (b : Nat → Bool) (s : Nat) : 0≤val b s :=
  tsum_nonneg (fun _ => mul_nonneg (bitReal_nonneg _) (by positivity))

theorem val_le_one (b : Nat → Bool) (s : Nat) : val b s≤1 := by
  unfold val
  refine le_trans ((val_summable b s).tsum_le_tsum ?_ digit_weight_summable) weight_sum.le
  intro n
  calc
    _ ≤ 1*(1/2:ℝ)^(n+1) := mul_le_mul_of_nonneg_right (bitReal_le_one _) (by positivity)
    _ = _ := one_mul _

theorem val_step (b : Nat → Bool) (s : Nat) :
    val b s = (bitReal (b s) + val b (s+1))/2 := by
  have hh := (val_summable b s).tsum_eq_zero_add
  change val b s = bitReal (b (s+0))*(1/2:ℝ)^(0+1) +
    (∑' n : Nat, bitReal (b (s+(n+1)))*(1/2:ℝ)^(n+1+1)) at hh
  rw [hh]
  have ht :
      (∑' n : Nat, bitReal (b (s+(n+1)))*(1/2:ℝ)^(n+1+1)) = val b (s+1)*(1/2) := by
    unfold val
    rw [← (val_summable b (s+1)).tsum_mul_right]
    apply tsum_congr
    intro n
    rw [pow_succ, ← mul_assoc, show s+(n+1)=s+1+n by omega]
  rw [ht]
  simp only [Nat.add_zero, Nat.zero_add, pow_one]
  linarith

theorem val_compl (b : Nat → Bool) (s : Nat) : val (fun i => !b i) s = 1-val b s := by
  have hh := (val_summable (fun i => !b i) s).tsum_add (val_summable b s)
  change
    (∑' n : Nat, (bitReal (!b (s+n))*(1/2:ℝ)^(n+1) + bitReal (b (s+n))*(1/2:ℝ)^(n+1)))
    = val (fun i => !b i) s + val b s at hh
  have hw n :
      bitReal (!b (s+n))*(1/2:ℝ)^(n+1) + bitReal (b (s+n))*(1/2:ℝ)^(n+1) =
      (1/2:ℝ)^(n+1) := by
    rw [← add_mul, bitReal_compl, sub_add_cancel, one_mul]
  simp_rw [hw,weight_sum] at hh
  linarith

theorem val_shift (b : Nat → Bool) (i s : Nat) :
    val (fun j => b (i+j)) s = val b (i+s) := by
  unfold val
  simp [Nat.add_assoc]

theorem digit_lower (b : Nat → Bool) (s j : Nat) :
    bitReal (b (s+j))*(1/2:ℝ)^(j+1) ≤ val b s := by
  induction j generalizing s with
  | zero =>
    rw [val_step]
    simp only [Nat.add_zero,Nat.zero_add,pow_one]
    linarith [val_nonneg b (s+1)]
  | succ j ih =>
    rw [val_step]
    have hh := ih (s+1)
    rw [show s+1+j=s+(j+1) by omega] at hh
    rw [pow_succ, ← mul_assoc]
    linarith [bitReal_nonneg (b s)]

def BothDigits (b : Nat → Bool) : Prop := ∀ s (d : Bool), ∃ j<4, b (s+j)=d

theorem val_range (b : Nat → Bool) (h : BothDigits b) (s : Nat) :
    1/16 ≤ val b s ∧ val b s ≤ 15/16 := by
  have lower (c : Nat → Bool) (hc : ∃ j<4, c (s+j)=true) : 1/16 ≤ val c s := by
    obtain ⟨j,hj,hd⟩ := hc
    have hl := digit_lower c s j
    rw [hd,bitReal_true,one_mul] at hl
    have he : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases he with rfl|rfl|rfl|rfl <;> norm_num at hl ⊢ <;> linarith
  refine ⟨lower b (h s true),?_⟩
  have hu := lower (fun i => !b i) (by
    obtain ⟨j,hj,hd⟩ := h s false
    exact ⟨j,hj,by simp [hd]⟩)
  rw [val_compl] at hu
  linarith

theorem bit_equal_of_close {b c : Nat → Bool} (hb : BothDigits b) (hc : BothDigits c) (s : Nat)
    (h : |val b s-val c s| < (1/16:ℝ)) : b s = c s := by
  have h₁ := val_range b hb (s+1)
  have h₂ := val_range c hc (s+1)
  rw [val_step b s,val_step c s, abs_lt] at h
  cases hb' : b s <;> cases hc' : c s <;>
    simp only [hb',hc',bitReal_false,bitReal_true] at h ⊢
  all_goals exact False.elim (by linarith [h.1,h.2,h₁.1,h₁.2,h₂.1,h₂.2])

/-- Uniform finite-prefix stability for all streams having both digits
in each consecutive four-position block. -/
theorem bits_close {b c : Nat → Bool} (hb : BothDigits b) (hc : BothDigits c) (s N : Nat)
    (h : |val b s-val c s| < (1/16:ℝ)*(1/2)^N) :
    ∀ j<N, b (s+j)=c (s+j) := by
  induction N generalizing s with
  | zero =>
    intro j hj
    omega
  | succ n ih =>
    have hpow : (1/2:ℝ)^(n+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsmall : |val b s-val c s| < (1/16:ℝ) := by
      calc
        _ < (1/16:ℝ)*(1/2)^(n+1) := h
        _ ≤ (1/16:ℝ)*1 := mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ = _ := mul_one _
    have he := bit_equal_of_close hb hc s hsmall
    have htail : |val b (s+1)-val c (s+1)| < (1/16:ℝ)*(1/2)^n := by
      have hi := h
      rw [val_step b s,val_step c s,he] at hi
      have hx : (bitReal (c s)+val b (s+1))/2 - (bitReal (c s)+val c (s+1))/2 =
        (val b (s+1)-val c (s+1))/2 := by linarith
      rw [hx,abs_div,show |(2:ℝ)|=2 by norm_num,pow_succ, ← mul_assoc] at hi
      linarith
    intro j hj
    cases j with
    | zero => simpa using he
    | succ j =>
      rw [show s+(j+1)=s+1+j by omega]
      exact ih (s+1) htail j (by omega)

theorem bits_eq_of_val_eq {b c : Nat → Bool} (hb : BothDigits b) (hc : BothDigits c)
    (h : val b 0 = val c 0) : b=c := by
  funext i
  have ht : |val b 0-val c 0| < (1/16:ℝ)*(1/2)^(i+1) := by
    rw [h,sub_self,abs_zero]
    positivity
  simpa using bits_close hb hc 0 (i+1) ht i (by omega)

#print axioms bits_close
#print axioms bits_eq_of_val_eq

end FixedConfidence

