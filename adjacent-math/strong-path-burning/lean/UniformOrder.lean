import BurningSemantics

namespace StrongPathBurning

def ceilDiv (n L : Nat) : Nat := (n+L-1)/L

theorem ceil_covers {n L : Nat} (hL : 0 < L) : n ≤ ceilDiv n L * L := by
  have h := Nat.div_add_mod (n+L-1) L
  have hr := Nat.mod_lt (n+L-1) hL
  rw [Nat.mul_comm L] at h
  unfold ceilDiv
  omega

theorem ceil_pos {n L : Nat} (hn : 0 < n) (hL : 0 < L) : 0 < ceilDiv n L := by
  by_cases hz : ceilDiv n L = 0
  · have he := ceil_covers (n := n) hL
    rw [hz,Nat.zero_mul] at he
    omega
  · omega

theorem pred_ceil_short {n L : Nat} (hn : 0 < n) (hL : 0 < L) :
    (ceilDiv n L-1)*L < n := by
  have hp := ceil_pos hn hL
  have hq := Nat.div_mul_le_self (n+L-1) L
  change ceilDiv n L * L ≤ n+L-1 at hq
  have he : (ceilDiv n L-1+1)*L = ceilDiv n L*L := by
    rw [show ceilDiv n L-1+1 = ceilDiv n L by omega]
  rw [Nat.add_mul,Nat.one_mul] at he
  omega

def cutIndex {n : Nat} (s : Nat) (a : Fin n) : Fin (ceilDiv n (2*s+1)) :=
  ⟨a.val/(2*s+1), (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (Nat.lt_of_lt_of_le a.isLt (ceil_covers (by omega)))⟩

def cutCenter {n : Nat} (hn : 0 < n) (s : Nat) (a : Fin (ceilDiv n (2*s+1))) : Fin n :=
  ⟨min (a.val*(2*s+1)+s) (n-1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)⟩

theorem cut_center_close {n : Nat} (hn : 0 < n) (s : Nat) (a : Fin n) :
    (cutCenter hn s (cutIndex s a)).val ≤ a.val+s ∧
      a.val ≤ (cutCenter hn s (cutIndex s a)).val+s := by
  have ha := a.isLt
  have he := Nat.div_add_mod a.val (2*s+1)
  rw [Nat.mul_comm (2*s+1)] at he
  have hr := Nat.mod_lt a.val (show 0 < 2*s+1 by omega)
  change min (a.val/(2*s+1)*(2*s+1)+s) (n-1) ≤ a.val+s ∧
    a.val ≤ min (a.val/(2*s+1)*(2*s+1)+s) (n-1)+s
  rw [Nat.min_def]
  split <;> omega

def tileIndex {n : Nat} (s : Nat) : {d : Nat} → Point n d → Point (ceilDiv n (2*s+1)) d
  | 0, _ => PUnit.unit
  | _+1, x => (cutIndex s x.1,tileIndex s x.2)

def tileCenter {n : Nat} (hn : 0 < n) (s : Nat) :
    {d : Nat} → Point (ceilDiv n (2*s+1)) d → Point n d
  | 0, _ => PUnit.unit
  | _+1, x => (cutCenter hn s x.1,tileCenter hn s x.2)

theorem tile_center_close {n d : Nat} (hn : 0 < n) (s : Nat) (x : Point n d) :
    Close s (tileCenter hn s (tileIndex s x)) x := by
  induction d with
  | zero => trivial
  | succ d ih =>
    have h := cut_center_close hn s x.1
    exact ⟨h.1,h.2,ih x.2⟩

/-- Integer-only form of the paper's uniform box-count estimate. -/
theorem tile_count_le_slots {n d s : Nat} (hn : 0 < n) (hd : 0 < d) (hs : 0 < s)
    (hpow : n^d ≤ s^(d+1)) : (ceilDiv n (2*s+1))^d ≤ s := by
  let k := ceilDiv n (2*s+1)
  change k^d ≤ s
  by_cases hk : k ≤ 1
  · exact Nat.le_trans (Nat.pow_le_pow_left hk d) (by simpa using (show 1 ≤ s by omega))
  · have hp := pred_ceil_short (n := n) (L := 2*s+1) hn (by omega)
    change (k-1)*(2*s+1) < n at hp
    have h1 : k*s ≤ (2*(k-1))*s := Nat.mul_le_mul_right _ (by omega)
    have h2 : (2*(k-1))*s ≤ (k-1)*(2*s+1) := by
      rw [Nat.mul_comm 2 (k-1),Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    have hn' := Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hp
    have h3 := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left hn' (by omega : d ≠ 0)) hpow
    rw [Nat.mul_pow,Nat.pow_succ] at h3
    have h4 := (Nat.mul_lt_mul_right (Nat.pow_pos (n := d) hs)).mp
      (show k^d * s^d < s * s^d by simpa only [Nat.mul_comm s (s^d)] using h3)
    omega

private theorem cover_of_prefix {n d : Nat}
    (cs : List (Point n d)) (tail : List (Option (Point n d))) {u v : Point n d}
    (hu : u ∈ cs) (hv : Close tail.length u v) :
    Covered (cs.map some ++ tail) v := by
  induction cs with
  | nil => cases hu
  | cons p cs ih =>
    rcases List.mem_cons.mp hu with rfl | hu
    · have hLen : tail.length ≤ (cs.map some ++ tail).length := by
        simp only [List.length_append,List.length_map]
        omega
      exact Or.inl ⟨u,rfl,close_mono hLen hv⟩
    · exact Or.inr (ih hu)

/-- With s satisfying n^d ≤ s^(d+1), the 2s-round process is legal
    and burns the entire product grid. -/
theorem uniform_schedule {n d s : Nat} (hn : 0 < n) (hd : 0 < d) (hs : 0 < s)
    (hpow : n^d ≤ s^(d+1)) : BurnsIn (2*s) n d := by
  let k := ceilDiv n (2*s+1)
  let cs : List (Point n d) := (enumerate k d).map (tileCenter hn s)
  have hLength : cs.length = k^d := by simp [cs,enumerate_length]
  have hSize : cs.length ≤ s := by
    rw [hLength]
    exact tile_count_le_slots hn hd hs hpow
  let tail : List (Option (Point n d)) := List.replicate (2*s-cs.length) none
  have hTail : tail.length = 2*s-cs.length := List.length_replicate
  have hR : s ≤ tail.length := by omega
  let w := cs.map some ++ tail
  have hL : w.length = 2*s := by
    simp only [w,List.length_append,List.length_map,hTail]
    omega
  rw [← hL]
  apply burns_of_cover
  intro x
  let u := tileCenter hn s (tileIndex s x)
  have hx : u ∈ cs := List.mem_map.mpr ⟨tileIndex s x,enumerate_complete _,rfl⟩
  have hc : Close s u x := tile_center_close hn s x
  exact cover_of_prefix cs tail hx (close_mono hR hc)

private theorem least_nat {P : Nat → Prop} (h : ∃ t, P t) : ∃ t, P t ∧ ∀ s, P s → t ≤ s := by
  classical
  obtain ⟨t,ht⟩ := h
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hp : ∃ s, P s ∧ s < t
    · obtain ⟨s,hs,hL⟩ := hp
      exact ih s hL hs
    · exact ⟨t,ht,fun s hs => Classical.byContradiction fun hn => hp ⟨s,hs,by omega⟩⟩

def BurningNumber (n d t : Nat) : Prop :=
  BurnsIn t n d ∧ ∀ s, BurnsIn s n d → t ≤ s

private theorem threshold {n d : Nat} (hn : 0 < n) :
    ∃ s, 0 < s ∧ n^d ≤ s^(d+1) ∧ (s-1)^(d+1) < n^d := by
  have H : n^d ≤ n^(d+1) := by
    rw [Nat.pow_succ,Nat.mul_comm (n^d) n]
    exact Nat.le_mul_of_pos_left _ hn
  obtain ⟨s,hs,hm⟩ := least_nat (P := fun s => n^d ≤ s^(d+1)) ⟨n,H⟩
  have hs' : 0 < s := by
    by_cases he : s = 0
    · have hpos : 0 < n^d := Nat.pow_pos hn
      simp [he] at hs
      omega
    · omega
  refine ⟨s,hs',hs,?_⟩
  apply Classical.byContradiction
  intro h
  have hp : n^d ≤ (s-1)^(d+1) := by omega
  have hm' := hm (s-1) hp
  omega

/-- The uniform absolute constants, expressed with exact integer powers:
    (1/2)*n^(d/(d+1)) ≤ t ≤ 4*n^(d/(d+1)), where t is the actual minimum
    length of a legal burning process. No analytic approximations occur. -/
theorem uniform_order_bounds {n d : Nat} (hn : 0 < n) (hd : 0 < d) :
    ∃ t, BurningNumber n d t ∧ n^d ≤ (2*t)^(d+1) ∧
      t^(d+1) ≤ 4^(d+1)*n^d := by
  obtain ⟨s,hs,hPow,hStrict⟩ := threshold (d := d) hn
  have hUs := uniform_schedule hn hd hs hPow
  obtain ⟨t,hBurn,hMin⟩ := least_nat (P := fun t => BurnsIn t n d) ⟨2*s,hUs⟩
  refine ⟨t,⟨hBurn,hMin⟩,uniform_power_lower hBurn,?_⟩
  have ht := hMin (2*s) hUs
  apply Nat.le_trans (Nat.pow_le_pow_left ht _)
  by_cases h1 : s = 1
  · have hp : 0 < n^d := Nat.pow_pos hn
    have h4 : 2*s ≤ 4 := by omega
    have hL : 4^(d+1) ≤ 4^(d+1)*n^d := by
      rw [Nat.mul_comm (4^(d+1)) (n^d)]
      exact Nat.le_mul_of_pos_left _ hp
    exact Nat.le_trans (Nat.pow_le_pow_left h4 _) hL
  · have hs2 : 2*s ≤ 4*(s-1) := by omega
    have hL := Nat.pow_le_pow_left hs2 (d+1)
    rw [Nat.mul_pow 4 (s-1) (d+1)] at hL
    exact Nat.le_trans hL (Nat.mul_le_mul_left _ (Nat.le_of_lt hStrict))

#print axioms uniform_schedule
#print axioms uniform_order_bounds

end StrongPathBurning
