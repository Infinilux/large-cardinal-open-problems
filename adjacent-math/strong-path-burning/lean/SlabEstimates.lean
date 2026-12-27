import SlabPacking

namespace StrongPathBurning

def totalSides (a : Nat) : List Nat → Nat
  | [] => 0
  | L::rest => slabSide a + totalSides (a+L) rest

def slabMoment (d a : Nat) : List Nat → Nat
  | [] => 0
  | L::rest => L * (slabSide a)^d + slabMoment d (a+L) rest

private theorem side_le {a L T : Nat} (hL : 0 < L) (hT : a+L ≤ T) : slabSide a ≤ 2*T := by
  unfold slabSide
  omega

theorem total_sides_le {a T : Nat} (g : List Nat) (hg : ∀ L ∈ g, 0 < L)
    (ht : a+g.sum ≤ T) : totalSides a g ≤ g.length*(2*T) := by
  induction g generalizing a with
  | nil => simp [totalSides]
  | cons L g ih =>
    have hL := hg L (by simp)
    have hT : a+L ≤ T := by simp only [List.sum_cons] at ht; omega
    have hg' : ∀ u ∈ g, 0 < u := fun u h => hg u (by simp [h])
    have ht' : (a+L)+g.sum ≤ T := by simp only [List.sum_cons] at ht; omega
    have h1 := side_le hL hT
    have h2 := ih hg' ht'
    rw [totalSides,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem slab_cost_scale (n e a : Nat) :
    slabCost n e a * (slabSide a)^e ≤ (n+slabSide a)^e := by
  unfold slabCost
  rw [← Nat.mul_pow]
  have h := Nat.div_mul_le_self (n+slabSide a-1) (slabSide a)
  have h' : ceilDiv n (slabSide a) * slabSide a ≤ n+slabSide a := Nat.le_trans h (by omega)
  exact Nat.pow_le_pow_left h' e

private theorem group_moment_bound {n e a L T : Nat} (hn : 0 < n)
    (hL : 0 < L) (hT : a+L ≤ T) :
    L*(slabSide a)^(e+1) ≤ (slabWidth n e a L+slabSide a)*(n+2*T)^e := by
  have hd := Nat.div_add_mod L (slabCost n e a)
  have hR := Nat.mod_lt L (slab_cost_pos (e := e) (a := a) hn)
  have hQ : L ≤ (slabCount n e a L+1)*slabCost n e a := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (slabCount n e a L)]
    change L ≤ slabCost n e a * (L / slabCost n e a) + slabCost n e a
    omega
  have hp := Nat.pow_le_pow_left
    (show n+slabSide a ≤ n+2*T from Nat.add_le_add_left (side_le hL hT) n) e
  have H := Nat.le_trans (slab_cost_scale n e a) hp
  calc
    L*(slabSide a)^(e+1) ≤ ((slabCount n e a L+1)*slabCost n e a)*(slabSide a)^(e+1) :=
      Nat.mul_le_mul_right _ hQ
    _ = ((slabCount n e a L+1)*slabSide a)*(slabCost n e a*(slabSide a)^e) := by
      rw [Nat.pow_succ]
      simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    _ ≤ ((slabCount n e a L+1)*slabSide a)*(n+2*T)^e := Nat.mul_le_mul_left _ H
    _ = (slabWidth n e a L+slabSide a)*(n+2*T)^e := by
      rw [Nat.add_mul,Nat.one_mul,slabWidth]

/-- Rounding each tile count and each number of slabs costs at most
    these explicit transverse and first-coordinate slack factors. -/
theorem total_width_moment {n e a T : Nat} (hn : 0 < n) (g : List Nat)
    (hg : ∀ L ∈ g, 0 < L) (ht : a+g.sum ≤ T) :
    slabMoment (e+1) a g ≤
      (totalSlabWidth n e a g + totalSides a g)*(n+2*T)^e := by
  induction g generalizing a with
  | nil => simp [slabMoment,totalSlabWidth,totalSides]
  | cons L g ih =>
    have hL := hg L (by simp)
    have hT : a+L ≤ T := by simp only [List.sum_cons] at ht; omega
    have hg' : ∀ u ∈ g, 0 < u := fun u h => hg u (by simp [h])
    have ht' : (a+L)+g.sum ≤ T := by simp only [List.sum_cons] at ht; omega
    have h1 := group_moment_bound (e := e) hn hL hT
    have h2 := ih hg' ht'
    rw [slabMoment,totalSlabWidth,totalSides]
    simp only [Nat.add_mul] at h1 h2 ⊢
    omega

private theorem power_difference_upper (x d : Nat) :
    (x+1)^(d+1) ≤ x^(d+1)+(d+1)*(x+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Nat.mul_le_mul_right (x+1) ih
    have hp := Nat.pow_le_pow_left (show x ≤ x+1 by omega) (d+1)
    have hP : (x+1)^(d+1)*(x+1) = (x+1)^((d+1)+1) := (Nat.pow_succ ..).symm
    rw [hP] at h
    refine Nat.le_trans h ?_
    calc
      (x^(d+1)+(d+1)*(x+1)^d)*(x+1) =
          x^((d+1)+1)+x^(d+1)+(d+1)*(x+1)^(d+1) := by
        rw [Nat.add_mul (x^(d+1)),Nat.mul_add (x^(d+1)) x 1,Nat.mul_one,
          Nat.mul_assoc (d+1),Nat.pow_succ x (d+1),Nat.pow_succ (x+1) d]
      _ ≤ x^((d+1)+1)+(x+1)^(d+1)+(d+1)*(x+1)^(d+1) := by omega
      _ = x^((d+1)+1)+((d+1)+1)*(x+1)^(d+1) := by
        rw [Nat.add_mul (d+1) 1,Nat.one_mul]
        omega

def sample (d j M : Nat) : Nat := ((List.range' j M).map (fun x => x^d)).sum

private theorem sample_succ_first (d j M : Nat) :
    sample d j (M+1) = j^d + sample d (j+1) M := by
  simp only [sample,List.range'_succ,List.map_cons,List.sum_cons]

private theorem sample_succ_last (d j M : Nat) :
    sample d j (M+1) = sample d j M + (j+M)^d := by
  simp only [sample,List.range'_1_concat,List.map_append,List.sum_append_nat,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]

theorem sample_lower (d M : Nat) : (M-1)^(d+1) ≤ (d+1)*sample d 0 M := by
  induction M with
  | zero => simp [sample]
  | succ M ih =>
    by_cases h : M = 0
    · subst M
      simp
    · have hM : M-1+1 = M := by omega
      have h1 := power_difference_upper (M-1) d
      rw [hM] at h1
      rw [sample_succ_last,Nat.zero_add,Nat.mul_add,show M+1-1 = M by omega]
      exact Nat.le_trans h1 (Nat.add_le_add_right ih _)

private theorem regular_moment_from (d j M L : Nat) :
    (L*(2*L)^d)*sample d j M ≤ slabMoment d (j*L) (List.replicate M L) := by
  induction M generalizing j with
  | zero => simp [sample,slabMoment]
  | succ M ih =>
    rw [sample_succ_first,List.replicate_succ,slabMoment,Nat.mul_add,
      ← Nat.succ_mul j L]
    have h : (2*L)^d*j^d ≤ (slabSide (j*L))^d := by
      rw [← Nat.mul_pow]
      apply Nat.pow_le_pow_left _ _
      unfold slabSide
      have he : (2*L)*j = 2*(j*L) := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      rw [he]
      omega
    exact Nat.add_le_add (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h) (ih (j+1))

theorem regular_moment_lower (d M L : Nat) :
    2^d*((M-1)*L)^(d+1) ≤ (d+1)*slabMoment d 0 (List.replicate M L) := by
  have h1 := Nat.mul_le_mul_left (L*(2*L)^d) (sample_lower d M)
  have h2 : (L*(2*L)^d)*sample d 0 M ≤ slabMoment d 0 (List.replicate M L) := by
    simpa only [Nat.zero_mul] using regular_moment_from d 0 M L
  have h3 := Nat.mul_le_mul_left (d+1) h2
  have he : (L*(2*L)^d)*(M-1)^(d+1) = 2^d*((M-1)*L)^(d+1) := by
    rw [Nat.mul_pow (M-1) L (d+1),Nat.mul_pow 2 L d,Nat.pow_succ L d]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [he] at h1
  exact Nat.le_trans h1 (by
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h3)

theorem equal_group_slab_criterion {n e M L : Nat} (hn : 0 < n) (hL : 0 < L)
    (h :
      (e+2)*(n+2*M*(M*L))*(n+2*(M*L))^e ≤ 2^(e+1)*((M-1)*L)^(e+2)) :
    BurnsIn (M*L) n (e+1) := by
  let g := List.replicate M L
  let T := M*L
  have hg : ∀ r ∈ g, 0 < r := fun r hr => (List.mem_replicate.mp hr).2.symm ▸ hL
  have hT : g.sum = T := List.sum_replicate_nat
  have hG : g.length = M := List.length_replicate
  have h1 := regular_moment_lower (e+1) M L
  have h2 := total_width_moment (e := e) (a := 0) (T := T) hn g hg (by rw [Nat.zero_add,hT]; exact Nat.le_refl _)
  have h3 := total_sides_le (a := 0) (T := T) g hg (by rw [Nat.zero_add,hT]; exact Nat.le_refl _)
  have hB : totalSides 0 g ≤ 2*M*T := by
    rw [hG] at h3
    rw [Nat.mul_comm 2 M,Nat.mul_assoc]
    exact h3
  have H : (e+2)*(n+2*M*T)*(n+2*T)^e ≤
      (e+2)*((totalSlabWidth n e 0 g+totalSides 0 g)*(n+2*T)^e) :=
    Nat.le_trans (Nat.le_trans h h1) (Nat.mul_le_mul_left _ h2)
  rw [Nat.mul_assoc] at H
  have H' := Nat.le_of_mul_le_mul_left H (show 0 < e+2 by omega)
  have hz : 0 < (n+2*T)^e := Nat.pow_pos (by omega)
  have hW := Nat.le_of_mul_le_mul_right H' hz
  have hc : n ≤ totalSlabWidth n e 0 g := by omega
  have out := slabs_burn hn g hc
  rwa [hT] at out

#print axioms equal_group_slab_criterion

end StrongPathBurning
