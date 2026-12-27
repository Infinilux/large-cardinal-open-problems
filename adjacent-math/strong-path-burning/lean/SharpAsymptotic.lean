import SlabEstimates
import SharperLower

namespace StrongPathBurning

/-- The ceiling of c_d n^(d/(d+1)), with no real arithmetic in the
    definition. It is the least s satisfying the indicated power bound. -/
def LeadingTarget (n d s : Nat) : Prop := (d+1)*n^d ≤ 2^d*s^(d+1)

def LeadingIndex (n d s : Nat) : Prop :=
  LeadingTarget n d s ∧ ∀ r, LeadingTarget n d r → s ≤ r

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

theorem exists_leading_index {n d : Nat} (hn : 0 < n) : ∃ s, LeadingIndex n d s := by
  apply least_nat
  let q := (d+1)*n
  have hN : n ≤ q := Nat.le_mul_of_pos_left _ (by omega)
  have hD : d+1 ≤ q := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (d+1) (show 1 ≤ n by omega)
  refine ⟨q,?_⟩
  unfold LeadingTarget
  have h1 := Nat.mul_le_mul hD (Nat.pow_le_pow_left hN d)
  rw [← Nat.pow_succ' (m := q) (n := d)] at h1
  exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

theorem leading_index_pos {n d s : Nat} (hn : 0 < n) (hs : LeadingIndex n d s) : 0 < s := by
  have h := hs.1
  unfold LeadingTarget at h
  by_cases hz : s = 0
  · simp [hz] at h
    have hP : 0 < (d+1)*n^d := Nat.mul_pos (by omega) (Nat.pow_pos hn)
    omega
  · omega

theorem leading_index_brackets {n d s : Nat} (hn : 0 < n) (hs : LeadingIndex n d s) :
    2^d*(s-1)^(d+1) < (d+1)*n^d ∧ (d+1)*n^d ≤ 2^d*s^(d+1) := by
  refine ⟨?_,hs.1⟩
  apply Classical.byContradiction
  intro h
  have hp := leading_index_pos hn hs
  have h' := hs.2 (s-1) (show LeadingTarget n d (s-1) from by unfold LeadingTarget; omega)
  omega

/-- At fixed d, the index s grows more slowly than n: any prescribed
    constant divisor C bounds it by ceil(n/C) for sufficiently large n. -/
theorem leading_index_small {n d s C : Nat} (hC : 0 < C)
    (hN : (d+1)*C^(d+1) ≤ n) (hs : LeadingIndex n d s) : s ≤ ceilDiv n C := by
  apply hs.2
  let r := ceilDiv n C
  have h1 : (d+1)*C^d ≤ r := by
    apply (Nat.le_div_iff_mul_le hC).mpr
    rw [Nat.mul_assoc,← Nat.pow_succ]
    change (d+1)*C^(d+1) ≤ n+C-1
    omega
  unfold LeadingTarget
  change (d+1)*n^d ≤ 2^d*r^(d+1)
  calc
    (d+1)*n^d ≤ (d+1)*(r*C)^d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ceil_covers hC) d)
    _ = ((d+1)*C^d)*r^d := by
      rw [Nat.mul_pow]
      simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
    _ ≤ r*r^d := Nat.mul_le_mul_right _ h1
    _ = r^(d+1) := (Nat.pow_succ').symm
    _ ≤ 2^d*r^(d+1) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

theorem leading_index_large {n d s R : Nat} (hn : 0 < n) (hd : 0 < d)
    (hN : 2^d*R^(d+1) < n) (hs : LeadingIndex n d s) : R ≤ s := by
  apply Classical.byContradiction
  intro h
  have hp := Nat.mul_le_mul_left (2^d) (Nat.pow_le_pow_left (show s ≤ R by omega) (d+1))
  have hnP : n ≤ n^d := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hn (show 1 ≤ d by omega)
  have hScale : n^d ≤ (d+1)*n^d := Nat.le_mul_of_pos_left _ (by omega)
  have hh := Nat.le_trans hnP (Nat.le_trans hScale (Nat.le_trans hs.1 hp))
  omega

private theorem ceil_le_self {n L : Nat} (hL : 0 < L) : ceilDiv n L ≤ n := by
  unfold ceilDiv
  apply (Nat.div_le_iff_le_mul hL).mpr
  have hn : n ≤ n*L := by
    rw [Nat.mul_comm n L]
    exact Nat.le_mul_of_pos_left _ hL
  omega

private theorem scaled_ceil_le {n C : Nat} (h : 2*C ≤ n) : C*ceilDiv n (2*C) ≤ n := by
  have hp := Nat.div_mul_le_self (n+2*C-1) (2*C)
  change ceilDiv n (2*C)*(2*C) ≤ n+2*C-1 at hp
  have he : ceilDiv n (2*C)*(2*C) = 2*(C*ceilDiv n (2*C)) := by
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [he] at hp
  omega

/-- Separated arithmetic bridge: if the equal-size groups consume little
    enough grid width compared to n, the headroom from using M-1 rather
    than M-2 group lengths defeats all slab rounding. -/
theorem leading_slab_schedule {n e s M L : Nat} (hn : 0 < n) (hM : 3 ≤ M)
    (hL : 0 < L) (hs : LeadingTarget n (e+1) s)
    (hS : s ≤ (M-2)*L) (hShort : (M-2)*(2*M*(M*L)) ≤ n) :
    BurnsIn (M*L) n (e+1) := by
  let a := M-2
  let b := M-1
  let T := M*L
  let X := n+2*M*T
  let Y := n+2*T
  have ha : 0 < a := by dsimp [a]; omega
  have hAB : a+1 = b := by dsimp [a,b]; omega
  have hAB' : a ≤ b := by omega
  have hX : a*X ≤ b*n := by
    change a*(n+2*M*T) ≤ b*n
    rw [Nat.mul_add,← hAB,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_left hShort _
  have hYlen : Y ≤ X := by
    change n+2*T ≤ n+2*M*T
    have hA : 2 ≤ 2*M := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hA) _
  have hY := Nat.le_trans (Nat.mul_le_mul_left a hYlen) hX
  have hXY : a^(e+1)*(X*Y^e) ≤ b^(e+1)*n^(e+1) := by
    have H := Nat.mul_le_mul hX (Nat.pow_le_pow_left hY e)
    rw [Nat.mul_pow (b) n e,Nat.mul_pow a Y e] at H
    rw [Nat.pow_succ, Nat.pow_succ b e,Nat.pow_succ n e]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H
  have hPower : b^(e+1)*(2^(e+1)*s^(e+2)) ≤
      a^(e+1)*(2^(e+1)*(b*L)^(e+2)) := by
    have hh : b^(e+1)*(2^(e+1)*s^(e+2)) ≤ b^(e+1)*(2^(e+1)*(a*L)^(e+2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS _))
    refine Nat.le_trans hh ?_
    rw [Nat.mul_pow a L (e+2),Nat.mul_pow b L (e+2),
      Nat.pow_succ a (e+1),Nat.pow_succ b (e+1)]
    have hc := Nat.mul_le_mul_left (a^(e+1)*(2^(e+1)*(b^(e+1)*L^(e+2)))) hAB'
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hc
  have hCrit : a^(e+1)*((e+2)*X*Y^e) ≤
      a^(e+1)*(2^(e+1)*(b*L)^(e+2)) := by
    calc
      a^(e+1)*((e+2)*X*Y^e) = (e+2)*(a^(e+1)*(X*Y^e)) := by
        simp only [Nat.mul_comm,Nat.mul_assoc]
      _ ≤ (e+2)*(b^(e+1)*n^(e+1)) := Nat.mul_le_mul_left _ hXY
      _ = b^(e+1)*((e+2)*n^(e+1)) := by
        simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
      _ ≤ b^(e+1)*(2^(e+1)*s^(e+2)) := Nat.mul_le_mul_left _ hs
      _ ≤ _ := hPower
  exact equal_group_slab_criterion hn hL (Nat.le_of_mul_le_mul_left hCrit (Nat.pow_pos ha))

/-- Parameterized asymptotic upper schedule: M can be fixed arbitrarily
    large before n grows. -/
theorem leading_schedule_eventually (e M : Nat) (hM : 3 ≤ M) :
    ∃ N, ∀ n s, N ≤ n → LeadingIndex n (e+1) s →
      BurnsIn (M*ceilDiv s (M-2)) n (e+1) := by
  let a := M-2
  let c := a*2*M*M
  let C := 2*c
  refine ⟨max C ((e+2)*C^(e+2)),?_⟩
  intro n s hN hs
  have ha : 0 < a := by dsimp [a]; omega
  have hM' : 0 < M := by omega
  have hc : 0 < c := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha (by decide)) hM') hM'
  have hC : 0 < C := Nat.mul_pos (by decide) hc
  have hNC : C ≤ n := Nat.le_trans (Nat.le_max_left _ _) hN
  have hn := Nat.lt_of_lt_of_le hC hNC
  have hPow : (e+2)*C^(e+2) ≤ n := Nat.le_trans (Nat.le_max_right _ _) hN
  have hS := leading_index_small hC (d := e+1) hPow hs
  have hPos := leading_index_pos hn hs
  let L := ceilDiv s a
  have hL : 0 < L := ceil_pos hPos ha
  have hLS : L ≤ s := ceil_le_self ha
  have hr : c*ceilDiv n C ≤ n := scaled_ceil_le hNC
  have hSmall : a*(2*M*(M*L)) ≤ n := by
    have h1 := Nat.mul_le_mul_left c (Nat.le_trans hLS hS)
    have h2 := Nat.le_trans h1 hr
    simpa only [c,Nat.mul_assoc] using h2
  have hAL : s ≤ a*L := by
    rw [Nat.mul_comm a L]
    exact ceil_covers ha
  exact leading_slab_schedule hn hM hL hs.1 hAL hSmall

/-- Exact integer version of the full fixed-dimension sharp asymptotic:
    take any positive precision K. Eventually the optimal legal burning
    number t satisfies s ≤ t+1 and K*t ≤ (K+1)*s, where s is exactly the
    ceiling of the asserted leading scale. In particular t/s tends to
    one as n grows. The construction uses no real convergence axioms. -/
theorem fixed_dimension_sharp (e K : Nat) (hK : 0 < K) :
    ∃ N, ∀ n, N ≤ n → ∃ s t,
      LeadingIndex n (e+1) s ∧ BurningNumber n (e+1) t ∧
      s ≤ t+1 ∧ K*t ≤ (K+1)*s := by
  let M := 4*K+2
  let a := M-2
  let R := 2*K*M
  have ha : a = 4*K := by dsimp [a,M]; omega
  have hM : 3 ≤ M := by dsimp [M]; omega
  obtain ⟨N,hSchedule⟩ := leading_schedule_eventually e M hM
  refine ⟨max N (2^(e+1)*R^(e+2)+1),?_⟩
  intro n hn
  have H : 2^(e+1)*R^(e+2) < n :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hN : N ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hPos : 0 < n := by omega
  obtain ⟨s,hs⟩ := exists_leading_index (d := e+1) hPos
  let L := ceilDiv s a
  have hBurn : BurnsIn (M*L) n (e+1) := hSchedule n s hN hs
  obtain ⟨t,ht,hMin⟩ := least_nat (P := fun t => BurnsIn t n (e+1)) ⟨M*L,hBurn⟩
  have hUpper := hMin (M*L) hBurn
  have hLower : s ≤ t+1 := hs.2 (t+1) (sharp_leading_lower ht)
  refine ⟨s,t,hs,⟨ht,hMin⟩,hLower,?_⟩
  have hR : R ≤ s := leading_index_large hPos (by omega) H hs
  have hMA : M*a ≤ 2*s := by
    rw [ha]
    have hh : M*(4*K) = 2*R := by
      calc
        M*(4*K) = ((2*2)*K)*M := Nat.mul_comm _ _
        _ = 2*((2*K)*M) := by rw [Nat.mul_assoc 2 2 K,Nat.mul_assoc 2 (2*K) M]
        _ = 2*R := rfl
    rw [hh]
    exact Nat.mul_le_mul_left _ hR
  have hAL : a*L ≤ s+a := by
    have hp := Nat.div_mul_le_self (s+a-1) a
    change L*a ≤ s+a-1 at hp
    rw [Nat.mul_comm a L]
    omega
  have hAT : a*t ≤ M*s+M*a := by
    refine Nat.le_trans (Nat.mul_le_mul_left a hUpper) ?_
    rw [Nat.mul_left_comm a M L,← Nat.mul_add]
    exact Nat.mul_le_mul_left M hAL
  have h1 : a*t ≤ (M+2)*s := by
    rw [Nat.add_mul]
    omega
  have h2 : 4*(K*t) ≤ 4*((K+1)*s) := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← ha,show 4*(K+1) = M+2 by dsimp [M]; omega]
    exact h1
  exact Nat.le_of_mul_le_mul_left h2 (by decide)

#print axioms fixed_dimension_sharp

end StrongPathBurning
