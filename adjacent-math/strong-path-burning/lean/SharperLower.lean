import BurningSemantics

namespace StrongPathBurning

/-- Discrete lower derivative of a power, proved without invoking an integral. -/
theorem power_finite_difference (x d : Nat) :
    x^(d+1)+(d+1)*x^d ≤ (x+1)^(d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Nat.mul_le_mul_right (x+1) ih
    rw [← Nat.pow_succ (x+1) (d+1)] at h
    apply Nat.le_trans _ h
    calc
      x^((d+1)+1) + ((d+1)+1)*x^(d+1) =
          x^((d+1)+1) + (d+1)*x^(d+1) + x^(d+1) := by
        rw [Nat.add_mul (d+1) 1,Nat.one_mul]
        omega
      _ ≤ x^((d+1)+1) + (d+1)*x^(d+1) + x^(d+1) + (d+1)*x^d := Nat.le_add_right _ _
      _ = (x^(d+1)+(d+1)*x^d)*(x+1) := by
        rw [Nat.add_mul (x^(d+1)) ((d+1)*x^d) (x+1)]
        rw [Nat.mul_add (x^(d+1)) x 1,Nat.mul_add ((d+1)*x^d) x 1,Nat.mul_one,Nat.mul_one]
        rw [← Nat.pow_succ x (d+1)]
        change x^((d+1)+1) + (d+1)*x^(d+1) + x^(d+1) + (d+1)*x^d =
          x^((d+1)+1) + x^(d+1) + ((d+1)*x^d*x + (d+1)*x^d)
        have hh : x^d*x = x^(d+1) := (Nat.pow_succ x d).symm
        rw [Nat.mul_assoc (d+1) (x^d) x,hh]
        omega

/-- Finite comparison giving the correct asymptotic leading lower constant. -/
theorem odd_sum_derivative_bound (d t : Nat) :
    (d+1)*oddPowerSum d t ≤ 2^d*(t+1)^(d+1) := by
  induction t with
  | zero => simp [oddPowerSum]
  | succ t ih =>
    have hR : (2*t+1)^d ≤ 2^d*(t+1)^d := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    have hp := Nat.mul_le_mul_left (d+1) hR
    have he : (d+1)*(2^d*(t+1)^d) = 2^d*((d+1)*(t+1)^d) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (d+1) (2^d),Nat.mul_assoc]
    rw [he] at hp
    have h := Nat.mul_le_mul_left (2^d) (power_finite_difference (t+1) d)
    rw [Nat.mul_add] at h
    rw [oddPowerSum,Nat.mul_add]
    exact Nat.le_trans (Nat.add_le_add ih hp) h

/-- The finite lower inequality
    b+1 ≥ ((d+1)/2^d)^(1/(d+1)) n^(d/(d+1))
    in exact natural-power form. -/
theorem sharp_leading_lower {n d t : Nat} (h : BurnsIn t n d) :
    (d+1)*n^d ≤ 2^d*(t+1)^(d+1) :=
  Nat.le_trans (Nat.mul_le_mul_left (d+1) (burn_volume_lower h))
    (odd_sum_derivative_bound d t)

#print axioms sharp_leading_lower

end StrongPathBurning
