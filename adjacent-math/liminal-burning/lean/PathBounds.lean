import PathLower
import ExactPath

namespace LiminalBurning

open StrongPathBurning (Point Close)

private theorem close_one_path {n : Nat} (a b : Fin n) :
    Close (n := n) 1 (d := 1) (a,PUnit.unit) (b,PUnit.unit) ↔ a = b ∨ PathAdj a b := by
  change (a.val ≤ b.val+1 ∧ b.val ≤ a.val+1 ∧ True) ↔ _
  unfold PathAdj
  constructor
  · rintro ⟨hl,hr,_⟩
    by_cases he : a.val = b.val
    · exact Or.inl (Fin.ext he)
    · exact Or.inr (by omega)
  · rintro (rfl|h)
    · exact ⟨by omega,by omega,True.intro⟩
    · exact ⟨by omega,by omega,True.intro⟩

private theorem spreads_project {n : Nat} (b : Fin n → Prop) (x : Fin n) :
    Spread (path n) b x ↔
      StrongPathBurning.Spread (fun p : Point n 1 => b p.1) (x,PUnit.unit) := by
  constructor
  · rintro (h | ⟨y,hy,he⟩)
    · exact ⟨(x,PUnit.unit),h,StrongPathBurning.close_refl _ _⟩
    · exact ⟨(y,PUnit.unit),hy,(close_one_path y x).mpr (Or.inr he)⟩
  · rintro ⟨⟨y,u⟩,hy,he⟩
    cases u
    rcases (close_one_path y x).mp he with h | h
    · exact Or.inl (h ▸ hy)
    · exact Or.inr ⟨y,hy,h⟩

private theorem options_project {n : Nat} (a : Option (Point n 1)) (x : Fin n) :
    a.map Prod.fst = some x ↔ a = some ((x,PUnit.unit) : Point n 1) := by
  cases a with
  | none => simp
  | some p =>
    rcases p with ⟨y,z⟩
    cases z
    simp

theorem run_project {n : Nat} (w : List (Option (Point n 1))) (b : Fin n → Prop) (x : Fin n) :
    ordinaryRun (path n) (w.map (Option.map Prod.fst)) b x ↔
      StrongPathBurning.Run w (fun p : Point n 1 => b p.1) (x,PUnit.unit) := by
  induction w generalizing b with
  | nil => exact Iff.rfl
  | cons a w ih =>
    change ordinaryRun (path n) (w.map (Option.map Prod.fst))
      (ordinaryRound (path n) (a.map Prod.fst) b) x ↔
        StrongPathBurning.Run w (StrongPathBurning.Round a (fun p : Point n 1 => b p.1))
          (x,PUnit.unit)
    rw [ih]
    have hEq : (fun p : Point n 1 => ordinaryRound (path n) (a.map Prod.fst) b p.1) =
        StrongPathBurning.Round a (fun p : Point n 1 => b p.1) := by
      funext p
      apply propext
      rcases p with ⟨y,z⟩
      cases z
      exact or_congr (spreads_project b y) (options_project a y)
    rw [hEq]

def LeastSqrt (n s : Nat) : Prop := n ≤ s^2 ∧ ∀ r, n ≤ r^2 → s ≤ r
def Optimum (G : Graph V) (k t : Nat) : Prop := Win G k t ∧ ∀ r, Win G k r → t ≤ r

private theorem least_nat {P : Nat → Prop} (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → a ≤ b := by
  classical
  obtain ⟨a,ha⟩ := h
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases hp : ∃ b, P b ∧ b < a
    · obtain ⟨b,hb,hB⟩ := hp
      exact ih b hB hb
    · exact ⟨a,ha,fun b hb => Classical.byContradiction (fun hn => hp ⟨b,hb,by omega⟩)⟩

private theorem least_sqrt_ex {n : Nat} (hn : 0 < n) : ∃ s, LeastSqrt n s :=
  least_nat ⟨n,by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ hn⟩

abbrev ceilDiv := StrongPathBurning.ceilDiv

private theorem ceil_le_iff {n d t : Nat} (h : 0 < d) :
    ceilDiv n d ≤ t ↔ n ≤ t*d := by
  change (n+d-1)/d ≤ t ↔ n ≤ t*d
  rw [Nat.div_le_iff_le_mul h]
  omega

/-- Entire main path result: exact finite bounds on the true optimal
    strategy horizon under persistent eligibility. -/
theorem path_bounds {n k : Nat} (hn : 0 < n) (hk : 0 < k) :
    ∃ s t, LeastSqrt n s ∧ Optimum (path n) k t ∧
      ceilDiv (n+1) (k+1) ≤ t ∧ t ≤ ceilDiv (n+1) (k+1)+s := by
  obtain ⟨s,hs⟩ := least_sqrt_ex hn
  have hB := (StrongPathBurning.path_burns_iff hn).mpr hs.1
  obtain ⟨w,hL,_,hW⟩ := hB
  let v : List (Option (Fin n)) := w.map (Option.map Prod.fst)
  have hV : v.length = s := (List.length_map _).trans hL
  have hv (x : Fin n) : ordinaryRun (path n) v (fun _ => False) x :=
    (run_project w _ x).mpr (hW (x,PUnit.unit))
  let q := ceilDiv (n+1) (k+1)
  have hq : n+1 ≤ (k+1)*q := by
    rw [Nat.mul_comm]
    exact StrongPathBurning.ceil_covers (by omega)
  have hN : 0 < (path n).vertices.length := by
    change 0 < (List.finRange n).length
    rwa [List.length_finRange]
  have hUp : Win (path n) k (q+s) := by
    rw [← hV]
    exact connected_upper (path n) (path_connected n) hN hk
      (by change (List.finRange n).length+1 ≤ (k+1)*q; rwa [List.length_finRange]) v hv
  obtain ⟨t,ht,hmin⟩ := least_nat ⟨q+s,hUp⟩
  have hLower := path_lower hn ht
  exact ⟨s,t,hs,⟨ht,hmin⟩,(ceil_le_iff (by omega)).mpr
    (by simpa only [Nat.mul_comm t (k+1)] using hLower),hmin _ hUp⟩

private theorem sqrt_ceil {n s C : Nat} (hC : 0 < C) (h : C*C ≤ n)
    (hs : LeastSqrt n s) : s ≤ ceilDiv n C := by
  let r := ceilDiv n C
  have hR : C ≤ r := by
    apply (Nat.le_div_iff_mul_le hC).mpr
    omega
  have hnR : n ≤ r*C := StrongPathBurning.ceil_covers hC
  apply hs.2
  rw [Nat.pow_two]
  exact Nat.le_trans hnR (Nat.mul_le_mul_left _ hR)

/-- Integer form of the path leading coefficient. For any precision J>0,
    if n is at least (4J(k+1))², the ratio of the optimal game duration
    to n/(k+1) is between 1 and 1+1/J. This also gives the regime
    k=o(sqrt n) with no assumption that k is fixed. -/
theorem path_leading {n k J : Nat} (hk : 0 < k) (hJ : 0 < J)
    (hn : (4*J*(k+1))^2 ≤ n) :
    ∃ t, Optimum (path n) k t ∧ n+1 ≤ (k+1)*t ∧
      J*((k+1)*t) ≤ (J+1)*n := by
  let A := J*(k+1)
  let C := 4*A
  have hA : 0 < A := Nat.mul_pos hJ (by omega)
  have hC : 0 < C := Nat.mul_pos (by decide) hA
  have hN : C*C ≤ n := by
    rw [Nat.pow_two,Nat.mul_assoc 4 J (k+1)] at hn
    exact hn
  have hNC : C ≤ n := Nat.le_trans (Nat.le_mul_of_pos_left _ hC) hN
  have hPos := Nat.lt_of_lt_of_le hC hNC
  obtain ⟨s,t,hs,hT,_,hU⟩ := path_bounds hPos hk
  refine ⟨t,hT,path_lower hPos hT.1,?_⟩
  have hsR := sqrt_ceil hC hN hs
  have hCbound : C*ceilDiv n C ≤ n+C-1 := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hCs := Nat.le_trans (Nat.mul_le_mul_left _ hsR) hCbound
  have hTwoS : 2*(A*s) ≤ n := by
    change (4*A)*s ≤ n+C-1 at hCs
    rw [Nat.mul_assoc] at hCs
    omega
  have hTwo : 2*A ≤ n := by
    change 4*A ≤ n at hNC
    omega
  have hQ : (k+1)*ceilDiv (n+1) (k+1) ≤ n+(k+1) := by
    rw [Nat.mul_comm]
    have hh := Nat.div_mul_le_self (n+1+(k+1)-1) (k+1)
    change ceilDiv (n+1) (k+1)*(k+1) ≤ n+1+(k+1)-1 at hh
    omega
  have hU' := Nat.mul_le_mul_left (k+1) hU
  rw [Nat.mul_add] at hU'
  have hK' : (k+1)*t ≤ n+(k+1)+(k+1)*s := by omega
  have hEnd := Nat.mul_le_mul_left J hK'
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc J (k+1) s] at hEnd
  change J*((k+1)*t) ≤ J*n+A+A*s at hEnd
  rw [Nat.add_mul J 1 n,Nat.one_mul]
  omega

#print axioms path_bounds
#print axioms path_leading

end LiminalBurning
