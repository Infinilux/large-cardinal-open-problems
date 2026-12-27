import AscentLower

namespace SimultaneousPatterns

theorem cuts_length (l : List α) : (cuts l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [cuts,ih]

theorem step_length (l : List Bool) : (step l).length = l.length := by
  simp [step,cuts_length]

theorem sum_map_upper (l : List α) (f : α → Nat) (b : Nat)
    (h : ∀ x ∈ l, f x ≤ b) : (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxs := ih (fun a ha => h a (List.mem_cons_of_mem x ha))
    have hx := h x (List.mem_cons_self ..)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem walks_width_upper (q b : Nat) (l : List Bool) (h : l.length ≤ b) :
    walks step q l ≤ b^q := by
  induction q generalizing l with
  | zero => exact Nat.le_refl _
  | succ q ih =>
    rw [walks,Nat.pow_succ,Nat.mul_comm]
    apply Nat.le_trans (sum_map_upper _ _ _ (fun a ha =>
      ih a (Nat.le_trans (step_size_bound l a ha) h)))
    rw [step_length]
    exact Nat.mul_le_mul_right _ h

theorem row_width_upper (r q : Nat) :
    row r q ≤ r*(r+1)^q := by
  unfold row
  suffices h : ((List.range r).map (fun j => walks step q (bits (initial r (j+2))))).sum ≤
      (List.range r).length * (r+1)^q from by simpa using h
  apply sum_map_upper
  intro j _
  apply walks_width_upper
  simp [bits,initial]

theorem iter_const (m k c : Nat) : iter m (fun _ => c) k = 2^m*c := by
  induction m generalizing k with
  | zero => simp [iter]
  | succ m ih => simp only [iter,ih,Nat.pow_succ,Nat.mul_assoc,Nat.two_mul, Nat.mul_add]

theorem iter_mono (m k : Nat) (f g : Nat → Nat) (h : ∀ a, f a ≤ g a) :
    iter m f k ≤ iter m g k := by
  induction m generalizing k with
  | zero => exact h k
  | succ m ih => exact Nat.add_le_add (ih k) (ih (k+1))

theorem choose_upper (m j : Nat) : choose m j ≤ 2^m := by
  change iter m (delta j) 0 ≤ 2^m
  have h := iter_mono m 0 (delta j) (fun _ => 1) (fun a => by simp [delta]; split <;> omega)
  simpa only [iter_const,Nat.mul_one] using h

theorem choose_zero_of_lt (m j : Nat) (h : m < j) : choose m j = 0 := by
  change iter m (delta j) 0 = 0
  rw [show iter m (delta j) 0 = iter m (fun _ => 0) 0 from
    iter_ext_range _ _ _ _ (fun a _ ha => by
      have he : a ≠ j := by omega
      simp [delta,he]), iter_const, Nat.mul_zero]

/-- A coarse upper count. M can be any bound on the tail power for
all legal numeric choices of the initial number of ascents. -/
theorem original_count_coarse_upper (n M : Nat)
    (hm : ∀ r, 1 ≤ r → 2*r ≤ n → (r+1)^(n-2*r) ≤ M) :
    ascentAvoidanceCount (n+1) ≤ 2^(n+1) * (1+n^3*M) := by
  rw [ordinaryGenerating_coefficients]
  have hbound : ∀ m ∈ List.range n,
      ((List.range (m+1)).map (fun r =>
        choose (m+1) (2*r) * row r (n-1-m))).sum ≤ n*(2^n*n*M) := by
    intro m hmem
    have hmn : m+1 ≤ n := by have := List.mem_range.mp hmem; omega
    have hU := sum_map_upper (List.range (m+1)) (fun r =>
        choose (m+1) (2*r) * row r (n-1-m)) (2^n*n*M) (fun r hr => by
      by_cases h2 : 2*r ≤ m+1
      · cases r with
        | zero => simp [row]
        | succ r =>
          have hM := hm (r+1) (by omega) (by omega)
          have hpow : (r+1+1)^(n-1-m) ≤ M := by
            apply Nat.le_trans _ hM
            exact Nat.pow_le_pow_right (by omega) (by omega)
          have hrow := row_width_upper (r+1) (n-1-m)
          have hpow2 : 2^(m+1) ≤ 2^n := Nat.pow_le_pow_right (by omega) hmn
          calc
            _ ≤ (2^n)*((r+1)*(r+1+1)^(n-1-m)) :=
              Nat.mul_le_mul (Nat.le_trans (choose_upper ..) hpow2) hrow
            _ ≤ (2^n)*(n*M) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hpow)
            _ = _ := by rw [Nat.mul_assoc]
      · rw [choose_zero_of_lt _ _ (by omega),Nat.zero_mul]; exact Nat.zero_le _)
    simp only [List.length_range] at hU
    exact Nat.le_trans hU (Nat.mul_le_mul_right _ hmn)
  have hs := sum_map_upper (List.range n) _ _ hbound
  simp only [List.length_range] at hs
  apply Nat.le_trans (Nat.add_le_add_left hs _)
  have he : (2^n + n*(n*(2^n*n*M))) = 2^n*(1+n^3*M) := by
    rw [Nat.mul_add,Nat.mul_one]
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    ac_rfl
  rw [he]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

end SimultaneousPatterns
