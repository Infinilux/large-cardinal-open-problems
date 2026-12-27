import Lean
set_option autoImplicit false

namespace ExcedanceVariance

/-- Positive and negative arc counts for a cyclic list of color differences. -/
def rises : List Int → Int
  | [] => 0
  | x :: xs => (if 0 < x then 1 else 0) + rises xs

def falls : List Int → Int
  | [] => 0
  | x :: xs => (if x < 0 then 1 else 0) + falls xs

/-- Signed color differences are nonzero, with absolute value at most k-1. -/
def Valid (k : Int) (xs : List Int) : Prop :=
  ∀ x ∈ xs, x ≠ 0 ∧ -(k - 1) ≤ x ∧ x ≤ k - 1

theorem count_eq_length {k : Int} {xs : List Int} (h : Valid k xs) :
    rises xs + falls xs = (xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : Valid k xs := fun y hy => h y (by simp [hy])
    specialize ih hs
    by_cases h₁ : 0 < x
    · have h₂ : ¬ x < 0 := by omega
      simp [rises, falls, h₁, h₂]
      omega
    · have h₂ : x < 0 := by omega
      simp [rises, falls, h₁, h₂]
      omega

/-- The two color-difference bounds before imposing the cyclic sum equation. -/
theorem sum_bounds {k : Int} {xs : List Int} (h : Valid k xs) :
    rises xs - (k - 1) * falls xs ≤ xs.sum ∧
    xs.sum ≤ (k - 1) * rises xs - falls xs := by
  induction xs with
  | nil => simp [rises, falls]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : Valid k xs := fun y hy => h y (by simp [hy])
    obtain ⟨hl, hu⟩ := ih hs
    by_cases h₁ : 0 < x
    · have h₂ : ¬ x < 0 := by omega
      simp [rises, falls, h₁, h₂, Int.mul_add]
      omega
    · have h₂ : x < 0 := by omega
      simp [rises, falls, h₁, h₂, Int.mul_add]
      omega

/-- A zero-sum cycle has at least `r` changes in each direction whenever
`k * (r - 1) < m`, in particular for `r = ceil(m/k)` and positive `k,m`. -/
theorem each_direction_ge {k r : Int} {xs : List Int} (hk : 0 ≤ k)
    (h : Valid k xs) (hz : xs.sum = 0)
    (hr : k * (r - 1) < (xs.length : Int)) :
    r ≤ rises xs ∧ r ≤ falls xs := by
  have hc := count_eq_length h
  have ⟨hl, hu⟩ := sum_bounds h
  have hp : (k - 1) * rises xs + rises xs = k * rises xs := by
    rw [Int.sub_mul]
    omega
  have hn : (k - 1) * falls xs + falls xs = k * falls xs := by
    rw [Int.sub_mul]
    omega
  constructor
  · by_cases hle : r ≤ rises xs
    · exact hle
    · have hm := Int.mul_le_mul_of_nonneg_left (show rises xs ≤ r - 1 by omega) hk
      omega
  · by_cases hle : r ≤ falls xs
    · exact hle
    · have hm := Int.mul_le_mul_of_nonneg_left (show falls xs ≤ r - 1 by omega) hk
      omega

/-- Both signed orientations of the circulation obey the same sharp integer cap. -/
theorem signed_circulation_bound {k r : Int} {xs : List Int} (hk : 0 ≤ k)
    (h : Valid k xs) (hz : xs.sum = 0)
    (hr : k * (r - 1) < (xs.length : Int)) :
    -((xs.length : Int) - 2*r) ≤ rises xs - falls xs ∧
    rises xs - falls xs ≤ (xs.length : Int) - 2*r := by
  have hc := count_eq_length h
  have ⟨hp, hn⟩ := each_direction_ge hk h hz hr
  omega

/-- Ceiling division, for a positive number of colors. -/
def ceilDiv (m k : Int) : Int := (m + k - 1) / k

theorem ceiling_threshold {m k : Int} (hk : 0 < k) :
    k * (ceilDiv m k - 1) < m := by
  have h := Int.ediv_mul_le (m + k - 1) (Int.ne_of_gt hk)
  rw [Int.mul_comm ((m + k - 1) / k) k] at h
  change k * ceilDiv m k ≤ m + k - 1 at h
  rw [Int.mul_sub, Int.mul_one]
  omega

theorem square_le_of_signed {x B : Int} (h₁ : -B ≤ x) (h₂ : x ≤ B) :
    x*x ≤ B*B := by
  have hB : 0 ≤ B := by omega
  have helper : ∀ {y : Int}, 0 ≤ y → y ≤ B → y*y ≤ B*B := by
    intro y hy h
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h hy)
      (Int.mul_le_mul_of_nonneg_right h hB)
  by_cases hx : 0 ≤ x
  · exact helper hx h₂
  · have hh := helper (y := -x) (by omega) (by omega)
    simpa only [Int.neg_mul_neg] using hh

/-- The squared circulation bound used for each directed cycle. -/
theorem squared_circulation_bound {k : Int} {xs : List Int} (hk : 0 < k)
    (h : Valid k xs) (hz : xs.sum = 0) :
    (rises xs - falls xs)*(rises xs - falls xs) ≤
      ((xs.length : Int) - 2*ceilDiv xs.length k) *
        ((xs.length : Int) - 2*ceilDiv xs.length k) := by
  have ⟨h₁,h₂⟩ := signed_circulation_bound (Int.le_of_lt hk) h hz
    (ceiling_threshold (m := xs.length) hk)
  exact square_le_of_signed h₁ h₂

/-- Differences of successive colors, returning to the initial color. -/
def closedDiff (start : Int) (a : Int) : List Int → List Int
  | [] => [start-a]
  | b :: bs => (b-a) :: closedDiff start b bs

theorem closedDiff_sum (start a : Int) (xs : List Int) :
    (closedDiff start a xs).sum = start-a := by
  induction xs generalizing a with
  | nil => simp [closedDiff]
  | cons b xs ih =>
    simp only [closedDiff, List.sum_cons, ih]
    omega

theorem closedDiff_length (start a : Int) (xs : List Int) :
    (closedDiff start a xs).length = xs.length+1 := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => simp [closedDiff, ih]

/-- Applies directly to a cycle in color order; hypotheses say that each
successive pair uses distinct colors in the given color range. -/
theorem of_cyclic_colors {k first : Int} {rest : List Int} (hk : 0 < k)
    (h : Valid k (closedDiff first first rest)) :
    let xs := closedDiff first first rest
    (rises xs - falls xs)*(rises xs - falls xs) ≤
      ((rest.length : Int) + 1 - 2*ceilDiv ((rest.length : Int) + 1) k) *
      ((rest.length : Int) + 1 - 2*ceilDiv ((rest.length : Int) + 1) k) := by
  dsimp
  have hh := squared_circulation_bound hk h (by simp [closedDiff_sum])
  simpa [closedDiff_length] using hh

/-- A nonnegative weighted list of directed cycles (repetitions allowed). -/
abbrev WeightedCycle := Rat × List Int

def actual (c : WeightedCycle) : Rat :=
  let d := rises c.2 - falls c.2
  c.1 * ((d*d : Int) : Rat)

def bound (k : Int) (c : WeightedCycle) : Rat :=
  let B := (c.2.length : Int) - 2*ceilDiv c.2.length k
  c.1 * ((B*B : Int) : Rat)

/-- Applying the cycle cap to a finite nonnegative weighted sum.
The graph/permutation covariance identity in the source is not formalized here. -/
theorem weighted_sum_bound {k : Int} (hk : 0 < k) {cs : List WeightedCycle}
    (hp : ∀ c ∈ cs, 0 ≤ c.1 ∧ Valid k c.2 ∧ c.2.sum = 0) :
    (cs.map actual).sum ≤ (cs.map (bound k)).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have ⟨hw, hv, hz⟩ := hp c (by simp)
    have ht : ∀ b ∈ cs, 0 ≤ b.1 ∧ Valid k b.2 ∧ b.2.sum = 0 :=
      fun b hb => hp b (by simp [hb])
    have hterm : actual c ≤ bound k c := by
      unfold actual bound
      exact Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr
        (squared_circulation_bound hk hv hz)) hw
    have hrest := ih ht
    simp only [List.map_cons, List.sum_cons]
    grind

/-- The covariances enter only through an identity and the minimum property.
This is the implication used to rule out a given number of colors. -/
theorem consequence_of_covariance_identity {k : Int} (hk : 0 < k)
    {cs : List WeightedCycle} {q value : Rat}
    (hmin : q ≤ value) (hid : value = (cs.map actual).sum)
    (hp : ∀ c ∈ cs, 0 ≤ c.1 ∧ Valid k c.2 ∧ c.2.sum = 0) :
    q ≤ (cs.map (bound k)).sum := by
  rw [hid] at hmin
  exact Rat.le_trans hmin (weighted_sum_bound hk hp)

-- Exact finite K₄ check, computed from the uniform permutation law.
def orders4 : List (List Nat) :=
  let u := List.range 4
  (u.flatMap fun a => u.flatMap fun b => u.flatMap fun c =>
    u.map fun d => [a,b,c,d]).filter fun l => l.eraseDups.length == 4

def fixedPoints4 (p : List Nat) : Nat :=
  (List.range 4).countP fun i => p.getD i 0 == i

def excedances4 (o p : List Nat) : Nat :=
  (List.range 4).countP fun i => o.idxOf i < o.idxOf (p.getD i 0)

def variance4 (a : List Nat → Nat) : Rat :=
  let mean : Rat := ((orders4.map fun p => (a p : Rat)).sum) / 24
  let second : Rat := ((orders4.map fun p =>
    let x : Rat := a p
    x*x).sum) / 24
  second - mean*mean

def q4 (o : List Nat) : Rat :=
  4 * variance4 (excedances4 o) - variance4 fixedPoints4

theorem orders4_size : orders4.length = 24 := by decide +kernel

theorem q4_exact (o : List Nat) (ho : o ∈ orders4) : q4 o = 2/3 := by
  have h : orders4.all (fun x => decide (q4 x = 2/3)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h o ho)

/-- Among the 24 permutations there are 8 three-cycles and 6 four-cycles. -/
def orbitLength4 (p : List Nat) (i : Nat) : Nat :=
  let p₁ := p.getD i 0
  let p₂ := p.getD p₁ 0
  let p₃ := p.getD p₂ 0
  if p₁ == i then 1 else if p₂ == i then 2 else if p₃ == i then 3 else 4

def someCycle4 (m : Nat) (p : List Nat) : Bool :=
  (List.range 4).any fun i => orbitLength4 p i == m

theorem cycle_counts4 :
    orders4.countP (someCycle4 3) = 8 ∧ orders4.countP (someCycle4 4) = 6 := by
  decide +kernel

def refinedThreeBound4 : Rat :=
  (orders4.countP (someCycle4 3) : Rat) / 24 * 1 +
  (orders4.countP (someCycle4 4) : Rat) / 24 * 0

def previousThreeBound4 : Rat :=
  (orders4.countP (someCycle4 3) : Rat) / 24 * 1 +
  (orders4.countP (someCycle4 4) : Rat) / 24 * (16/9)

theorem k4_strict_improvement (o : List Nat) (ho : o ∈ orders4) :
    refinedThreeBound4 < q4 o ∧ q4 o ≤ previousThreeBound4 := by
  rw [q4_exact o ho]
  decide +kernel

#print axioms of_cyclic_colors
#print axioms consequence_of_covariance_identity
#print axioms k4_strict_improvement
end ExcedanceVariance
