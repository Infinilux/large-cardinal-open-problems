/-
整题覆盖（第一篇）：前缀词的循环旋转、四位界、与长循环词的隔离、旋转的时间演化。仓库已有，本次迁移核对。
-/

import MathlibEnv.SboThueMorse

namespace FixedConfidence

def cy (m s : Nat) (flip : Bool) (i : Nat) : Bool :=
  if flip then !tm ((s+i)%m) else tm ((s+i)%m)

theorem cy_xor_injective (flip a b : Bool) :
    ((if flip then !a else a) = (if flip then !b else b)) ↔ a=b := by
  cases flip <;> cases a <;> cases b <;> decide

theorem cy_period (m s : Nat) (f : Bool) (i : Nat) :
    cy m s f (i+m) = cy m s f i := by
  simp [cy, ← Nat.add_assoc]

theorem cy_add_period (m s t i : Nat) (f : Bool) :
    cy m s f (i+m*t) = cy m s f i := by
  simp [cy, ← Nat.add_assoc]

theorem cy_shift (m s i k : Nat) (f : Bool) :
    cy m s f (i+k) = cy m ((s+i)%m) f k := by
  change (if f then !tm ((s+(i+k))%m) else tm ((s+(i+k))%m)) =
    (if f then !tm (((s+i)%m+k)%m) else tm (((s+i)%m+k)%m))
  rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem tm_one : tm 1 = true := by
  have hh : tm 1 = !tm 0 := tm_odd 0
  simpa using hh

/-- Each group of four cyclic bits contains both bit values. -/
theorem cy_has_both (m s i : Nat) (hm : 2≤m) (f b : Bool) :
    ∃ j < 4, cy m s f (i+j) = b := by
  apply Classical.byContradiction
  intro hn
  have hh : ∀ j<4, cy m s f (i+j) = !b := by
    intro j hj
    have h : cy m s f (i+j) ≠ b := fun hjb => hn ⟨j,hj,hjb⟩
    revert h
    cases b <;> cases cy m s f (i+j) <;> decide
  let r := (s+i)%m
  have hr : r<m := Nat.mod_lt _ (by omega)
  let d := m-r
  have hd : r+d=m := by dsimp [d]; omega
  by_cases h : 3 ≤ d
  · have h0 : (r+0)%m=r := by simp [Nat.mod_eq_of_lt hr]
    have h1 : (r+1)%m=r+1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (r+2)%m=r+2 := Nat.mod_eq_of_lt (by omega)
    have hb j (hj : j<4) : cy m r f j = !b :=
      (cy_shift m s i j f).symm.trans (hh j hj)
    have e1 : cy m r f 0 = cy m r f 1 := (hb 0 (by decide)).trans (hb 1 (by decide)).symm
    have e2 : cy m r f 1 = cy m r f 2 := (hb 1 (by decide)).trans (hb 2 (by decide)).symm
    unfold cy at e1 e2
    rw [h0,h1] at e1
    rw [h1,h2] at e2
    exact tm_no_three r ⟨(cy_xor_injective f _ _).mp e1,
      (cy_xor_injective f _ _).mp (by simpa [Nat.add_assoc] using e2)⟩
  · have hb j (hj : j<4) : cy m r f j = !b :=
      (cy_shift m s i j f).symm.trans (hh j hj)
    have eq : cy m r f d = cy m r f (d+1) := (hb d (by omega)).trans (hb (d+1) (by omega)).symm
    unfold cy at eq
    have h1 : r+(d+1)=m+1 := by omega
    rw [hd,h1,Nat.mod_self,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : 1<m)] at eq
    have he := (cy_xor_injective f _ _).mp eq
    simp [tm_one] at he

/-- A long enough cycle cannot agree with a p-periodic stream for its first
6p entries, because at least one whole cube would fit between seams. -/
theorem cy_long_prefix_not_periodic (m s p : Nat) (hp : 0<p) (hm : 6*p≤m)
    (f : Bool) (a : Nat → Bool)
    (ha : ∀ i, a (i+p)=a i) :
    ¬ (∀ i<6*p, cy m s f i = a i) := by
  intro h
  let r := s%m
  have hr : r<m := Nat.mod_lt _ (by omega)
  have hrs j : cy m s f j = cy m r f j := by
    simpa using cy_shift m s 0 j f
  by_cases hlen : r+3*p ≤ m
  · apply tm_cube_free p hp r
    intro j hj
    have h₁ := h j (by omega)
    have h₂ := h (j+p) (by omega)
    rw [hrs, ← ha j, ← h₂, hrs] at h₁
    unfold cy at h₁
    have h₁' : r+j<m := by omega
    have h₂' : r+(j+p)<m := by omega
    rw [Nat.mod_eq_of_lt h₁',Nat.mod_eq_of_lt h₂'] at h₁
    exact (cy_xor_injective f _ _).mp (by simpa [Nat.add_assoc] using h₁)
  · let d := m-r
    have hd : r+d=m := by dsimp [d]; omega
    have hd' : d<3*p := by dsimp [d]; omega
    apply tm_cube_free p hp 0
    intro j hj
    have h₁ := h (d+j) (by omega)
    have h₂ := h (d+j+p) (by omega)
    rw [hrs, ← ha (d+j), ← h₂, hrs] at h₁
    unfold cy at h₁
    have h3 : r+(d+j)=m+j := by omega
    have h4 : r+(d+j+p)=m+(j+p) := by omega
    rw [h3,h4,Nat.add_mod_left,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : j<m),Nat.mod_eq_of_lt (by omega : j+p<m)] at h₁
    simpa using (cy_xor_injective f _ _).mp h₁

private theorem cy_unflip (m s i : Nat) (b : Bool) :
    cy m s b i = false ↔ cy m s false i = b := by
  unfold cy
  cases b <;> cases tm ((s+i)%m) <;> decide

theorem cy_last_flip (m s : Nat) (b : Bool) :
    cy m s (cy m s false (m-1) ^^ b) (m-1) = b := by
  unfold cy
  cases tm ((s+(m-1))%m) <;> cases b <;> decide

theorem cy_same_last {m n s t : Nat} (hm : 0<m) (hn : 0<n)
    (f g : Bool) (h : cy m s f = cy n t g) :
    cy m s f (m-1) = cy n t g (n-1) := by
  have h₁ : (m-1)+m*(n-1)=m*n-1 := by
    have he : m * (n-1+1) = m*n := by congr; omega
    rw [Nat.mul_add,Nat.mul_one] at he
    omega
  have h₂ : (n-1)+n*(m-1)=m*n-1 := by
    have he : n * (m-1+1) = m*n := by rw [Nat.mul_comm]; congr; omega
    rw [Nat.mul_add,Nat.mul_one] at he
    omega
  calc
    cy m s f (m-1) = cy m s f (m*n-1) := by
      rw [← h₁,cy_add_period]
    _ = cy n t g (m*n-1) := congrFun h _
    _ = cy n t g (n-1) := by rw [← h₂,cy_add_period]

def phase (m t : Nat) : Nat := m-1-t%m

theorem phase_lt (m t : Nat) (hm : 0<m) : phase m t<m := by
  unfold phase
  omega

theorem phase_succ (m t : Nat) (hm : 0<m) :
    (phase m (t+1)+1)%m = phase m t := by
  have h := Nat.mod_lt t hm
  have hmod : (t+1)%m = ((t%m)+1)%m := by rw [Nat.mod_add_mod]
  unfold phase
  rw [hmod]
  by_cases ht : t%m+1<m
  · rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (by omega : m-1-(t%m+1)+1<m)]
    omega
  · have het : t%m+1=m := by omega
    rw [het,Nat.mod_self,Nat.sub_zero,show m-1+1=m by omega,Nat.mod_self]
    omega

theorem phase_reverse_shift (m t i : Nat) (hm : 0<m) :
    cy m (phase m (t+1)) false (i+1) = cy m (phase m t) false i := by
  rw [Nat.add_comm i 1,cy_shift,phase_succ m t hm]

theorem phase_head (m t : Nat) (hm : 0<m) :
    cy m (phase m (t+1)) false 0 = cy m (phase m t) false (m-1) := by
  have hp := phase_reverse_shift m t (m-1) hm
  rw [show m-1+1=m by omega] at hp
  calc
    _ = cy m (phase m (t+1)) false m := by
      simpa only [Nat.zero_add] using (cy_period m (phase m (t+1)) false 0).symm
    _ = _ := hp

theorem phase_period (m t : Nat) :
    phase m (t+m) = phase m t := by simp [phase]

theorem phase_distinct_initial {m t : Nat} (hm : 2≤m) (ht : 0<t) (htm : t<m) :
    cy m (phase m t) false ≠ cy m (phase m 0) false := by
  intro he
  have hh j : tm ((j+(m-t))%m) = tm (j%m) := by
    have hhj := congrFun he (j+1)
    unfold cy phase at hhj
    simp only [Bool.false_eq_true, ite_false, Nat.zero_mod, Nat.sub_zero] at hhj
    rw [Nat.mod_eq_of_lt htm] at hhj
    have h1 : m-1-t+(j+1)=j+(m-t) := by omega
    have h2 : m-1+(j+1)=j+m := by omega
    rw [h1,h2,Nat.add_mod_right] at hhj
    exact hhj
  by_cases h : 2*(m-t) ≤ m
  · apply tm_prefix_not_square (m-t) (by omega)
    intro i hi
    have hi₁ : i<m := by omega
    have hi₂ : i+(m-t)<m := by omega
    have hi' := hh i
    rw [Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at hi'
    exact hi'.symm
  · apply tm_prefix_not_square t ht
    intro i hi
    have hi₁ : i<m := by omega
    have hi₂ : i+t<m := by omega
    have hi' := hh (i+t)
    rw [show i+t+(m-t)=i+m by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt hi₁,Nat.mod_eq_of_lt hi₂] at hi'
    exact hi'

#print axioms cy_long_prefix_not_periodic
#print axioms phase_distinct_initial

end FixedConfidence

