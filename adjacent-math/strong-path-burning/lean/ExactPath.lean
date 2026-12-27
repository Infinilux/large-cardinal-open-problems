import UniformOrder

namespace StrongPathBurning

theorem odd_sum_one (t : Nat) : oddPowerSum 1 t = t^2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [oddPowerSum,ih,Nat.pow_one,Nat.pow_succ (t+1) 1,Nat.pow_one]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    rw [Nat.pow_succ t 1,Nat.pow_one]
    omega

private theorem line_cover (n : Nat) (hn : 0 < n) (t : Nat) :
    ∃ w : List (Option (Point n 1)), w.length = t ∧
      ∀ x : Point n 1, x.1.val < t^2 → Covered w x := by
  induction t with
  | zero =>
    exact ⟨[],rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ t ih =>
    obtain ⟨w,hw,hC⟩ := ih
    let center : Point n 1 :=
      (⟨min (t^2+t) (n-1),Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)⟩,PUnit.unit)
    refine ⟨some center :: w,by simp [hw],?_⟩
    intro x hx
    by_cases he : x.1.val < t^2
    · exact Or.inr (hC x he)
    · have hv := x.1.isLt
      have hEq : (t+1)^2 = t^2+2*t+1 := by
        rw [Nat.pow_succ (t+1) 1,Nat.pow_one,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
        rw [Nat.pow_succ t 1,Nat.pow_one]
        omega
      have hLo : t^2 ≤ x.1.val := Nat.le_of_not_gt he
      have hHi : x.1.val ≤ t^2+2*t := by
        have hX : x.1.val < t^2+2*t+1 := hEq ▸ hx
        omega
      clear hx hEq
      have h : Close t center x := by
        change min (t^2+t) (n-1) ≤ x.1.val+t ∧
          x.1.val ≤ min (t^2+t) (n-1)+t ∧ True
        rw [Nat.min_def]
        split <;> exact ⟨by omega,by omega,True.intro⟩
      exact Or.inl ⟨center,rfl,hw.symm ▸ h⟩

/-- Classical one-dimensional exact subcase, independently verified
    for the same operational ignition rules as the d-dimensional theorem. -/
theorem path_burns_iff {n t : Nat} (hn : 0 < n) : BurnsIn t n 1 ↔ n ≤ t^2 := by
  constructor
  · intro h
    have hV := burn_volume_lower h
    rwa [Nat.pow_one,odd_sum_one] at hV
  · intro h
    obtain ⟨w,hL,hC⟩ := line_cover n hn t
    rw [← hL]
    exact burns_of_cover w (fun q => hC q (Nat.lt_of_lt_of_le q.1.isLt h))

theorem path_number_iff {n t : Nat} (hn : 0 < n) :
    BurningNumber n 1 t ↔ n ≤ t^2 ∧ ∀ s, n ≤ s^2 → t ≤ s := by
  unfold BurningNumber
  simp only [path_burns_iff hn]

#print axioms path_burns_iff
#print axioms path_number_iff

end StrongPathBurning
