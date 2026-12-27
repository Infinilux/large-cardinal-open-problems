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
The orientation-fiber moment identity is proved below. -/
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

/-- An implication used to rule out a given number of colors given a
quadratic-form representation. See `OrientationLaw.chromatic_variance_bound`
for a direct variance bound that does not assume the covariance identity. -/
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

namespace ExcedanceVariance
namespace OrientationLaw

/-- Average over the two equally likely directions of each cycle.
A cycle of length one or two has no orientation bit. The parameter `r`
is a running total for the signed long-cycle circulation. -/
def orientAvg (g : Rat → Rat) : List Rat → Rat → Rat
  | [], r => g r
  | s :: ss, r => (orientAvg g ss (r+s) + orientAvg g ss (r-s)) / 2

def squareSum (ss : List Rat) : Rat :=
  (ss.map fun s => s*s).sum

theorem orient_polynomial (a b c : Rat) (ss : List Rat) (r : Rat) :
    orientAvg (fun x => a*x*x + b*x + c) ss r =
      a*r*r + b*r + c + a*squareSum ss := by
  induction ss generalizing r with
  | nil => simp [orientAvg, squareSum, Rat.add_zero]
  | cons s ss ih =>
    simp only [orientAvg, ih, squareSum, List.map_cons, List.sum_cons]
    grind

/-- Compute a moment from literal ascent counts: each cycle contributes either
the first count or the second count, according to its direction. Start at
the number of transpositions, which contribute one ascent each. -/
def countAvg (g : Rat → Rat) : List (Rat × Rat) → Rat → Rat
  | [], x => g x
  | (a,d) :: cs, x => (countAvg g cs (x+a) + countAvg g cs (x+d)) / 2

def signedCounts (cs : List (Rat × Rat)) : List Rat :=
  cs.map fun p => p.1-p.2

def movedCounts (cs : List (Rat × Rat)) : Rat :=
  (cs.map fun p => p.1+p.2).sum

/-- Bridge from choosing literal ascent counts to choosing signed circulation.
The two input coordinates are the forward and backward ascent counts. -/
theorem countAvg_eq (g : Rat → Rat) (cs : List (Rat × Rat)) (x : Rat) :
    countAvg g cs x =
      orientAvg (fun s => g ((2*x + movedCounts cs + s)/2)) (signedCounts cs) 0 := by
  have h (cs : List (Rat × Rat)) (x r : Rat) :
      countAvg g cs (x+r/2) =
        orientAvg (fun s => g ((2*x + movedCounts cs + s)/2)) (signedCounts cs) r := by
    induction cs generalizing x r with
    | nil =>
      simp only [countAvg, orientAvg, movedCounts, List.map_nil, List.sum_nil, signedCounts]
      congr 1
      grind
    | cons hd cs ih =>
      obtain ⟨a,d⟩ := hd
      simp only [countAvg, orientAvg, movedCounts, signedCounts, List.map_cons, List.sum_cons]
      rw [show x+r/2+a = x+(a+d)/2+(r+(a-d))/2 by grind,
          show x+r/2+d = x+(a+d)/2+(r-(a-d))/2 by grind, ih, ih]
      have he : (fun s => g ((2*(x+(a+d)/2) + movedCounts cs + s)/2)) =
          (fun s => g ((2*x + (a+d + (cs.map fun p => p.1+p.2).sum) + s)/2)) := by
        funext s
        congr 1
        simp only [movedCounts]
        grind
      rw [he]
      rfl
  have hz : (0 : Rat)/2 = 0 := by rw [Rat.div_def, Rat.zero_mul]
  simpa only [hz, Rat.add_zero] using h cs x 0

/-- A fiber groups supported permutations that differ only by reversal of
their long cycles. Each such reversal preserves the fixed-point count and
cycle lengths. A forest of signed circulations labels one representative
orientation of each long cycle; `mass` is the probability of the whole fiber. -/
structure Fiber where
  mass : Rat
  fixedPoints : Rat
  circulations : List Rat

def expectation (fs : List Fiber) (g : Fiber → Rat) : Rat :=
  match fs with
  | [] => 0
  | f :: rest => f.mass * g f + expectation rest g

theorem expectation_affine (fs : List Fiber) (g h : Fiber → Rat) (a b c : Rat) :
    expectation fs (fun f => a*g f + b*h f + c) =
      a*expectation fs g + b*expectation fs h + c*expectation fs (fun _ => 1) := by
  induction fs with
  | nil => simp [expectation, Rat.mul_zero, Rat.add_zero]
  | cons f fs ih =>
    simp only [expectation]
    rw [ih]
    grind

def excedance (n : Rat) (f : Fiber) (s : Rat) : Rat :=
  (n - f.fixedPoints + s)/2

/-- If the vertex count is fixed + twice the transposition count + the
number on long cycles, the moment definition agrees with the actual
ascents computed from the cycle decomposition, for every statistic `g`. -/
theorem moment_from_ascent_counts
    (g : Rat → Rat) (n p : Rat) (f : Fiber) (cs : List (Rat × Rat))
    (hs : f.circulations = signedCounts cs)
    (hn : n = f.fixedPoints + 2*p + movedCounts cs) :
    orientAvg (fun s => g (excedance n f s)) f.circulations 0 =
      countAvg g cs p := by
  rw [countAvg_eq, hs]
  have he : (fun s => g (excedance n f s)) =
      (fun s => g ((2*p + movedCounts cs + s)/2)) := by
    funext s
    congr 1
    unfold excedance
    rw [hn]
    grind
  rw [he]

def excMean (n : Rat) (fs : List Fiber) : Rat :=
  expectation fs fun f => orientAvg (excedance n f) f.circulations 0

def excSecond (n : Rat) (fs : List Fiber) : Rat :=
  expectation fs fun f =>
    orientAvg (fun s => excedance n f s * excedance n f s) f.circulations 0

def fixMean (fs : List Fiber) : Rat :=
  expectation fs Fiber.fixedPoints

def fixSecond (fs : List Fiber) : Rat :=
  expectation fs fun f => f.fixedPoints*f.fixedPoints

def circulationsSecond (fs : List Fiber) : Rat :=
  expectation fs fun f => squareSum f.circulations

theorem excMean_eq (n : Rat) (fs : List Fiber)
    (hn : expectation fs (fun _ => 1) = 1) :
    excMean n fs = (n - fixMean fs)/2 := by
  unfold excMean
  have hp (f : Fiber) :
      orientAvg (excedance n f) f.circulations 0 =
        (-1/2)*f.fixedPoints + (n/2) := by
    have hfun : excedance n f =
        (fun x => (0 : Rat)*x*x + (1/2)*x + (n-f.fixedPoints)/2) := by
      funext x
      unfold excedance
      grind
    rw [hfun, orient_polynomial]
    grind
  rw [show (fun f => orientAvg (excedance n f) f.circulations 0) = _ from funext hp]
  have h := expectation_affine fs Fiber.fixedPoints (fun _ => 0) (-1/2) 0 (n/2)
  simp only [Rat.zero_mul, Rat.add_zero, hn, Rat.mul_one] at h
  unfold fixMean
  rw [h]
  grind

theorem excSecond_eq (n : Rat) (fs : List Fiber)
    (hn : expectation fs (fun _ => 1) = 1) :
    excSecond n fs =
      (n*n - 2*n*fixMean fs + fixSecond fs + circulationsSecond fs)/4 := by
  unfold excSecond
  have hp (f : Fiber) :
      orientAvg (fun s => excedance n f s * excedance n f s) f.circulations 0 =
        (1/4)*(f.fixedPoints*f.fixedPoints + squareSum f.circulations) +
          (-n/2)*f.fixedPoints + (n*n/4) := by
    have hfun :
        (fun s => excedance n f s * excedance n f s) =
        (fun x => (1/4 : Rat)*x*x + ((n-f.fixedPoints)/2)*x +
          (n-f.fixedPoints)*(n-f.fixedPoints)/4) := by
      funext x
      unfold excedance
      grind
    rw [hfun, orient_polynomial]
    grind
  rw [show (fun f => orientAvg (fun s => excedance n f s * excedance n f s)
      f.circulations 0) = _ from funext hp]
  rw [expectation_affine]
  have h := expectation_affine fs (fun f => f.fixedPoints*f.fixedPoints)
    (fun f => squareSum f.circulations) 1 1 0
  simp only [Rat.one_mul, Rat.zero_mul, Rat.add_zero] at h
  rw [h, hn, Rat.mul_one]
  unfold fixMean fixSecond circulationsSecond
  grind

/-- The source covariance identity, written without its matrix notation:
for the law defined by the finite reversal fibers, four times the excedance
variance minus the fixed-point variance is the mean sum of squared
circulations. This is not postulated as a hypothesis. -/
theorem variance_eq (n : Rat) (fs : List Fiber)
    (hn : expectation fs (fun _ => 1) = 1) :
    4 * (excSecond n fs - excMean n fs * excMean n fs) -
      (fixSecond fs - fixMean fs * fixMean fs) = circulationsSecond fs := by
  rw [excSecond_eq n fs hn, excMean_eq n fs hn]
  grind

/-- Cycle data in color order, retaining the integer differences rather than
just their circulations. All cycles here have length at least three; fixed
points and transpositions do not contribute to the signed circulation. -/
structure ColoredFiber where
  mass : Rat
  fixedPoints : Nat
  differences : List (List Int)

def circulation (xs : List Int) : Rat := (rises xs - falls xs : Int)

def ColoredFiber.toFiber (f : ColoredFiber) : Fiber :=
  ⟨f.mass, f.fixedPoints, f.differences.map circulation⟩

def cycleCap (k : Int) (xs : List Int) : Rat :=
  let B := (xs.length : Int) - 2*ceilDiv xs.length k
  (B*B : Int)

def colorBound (k : Int) (fs : List ColoredFiber) : Rat :=
  match fs with
  | [] => 0
  | f :: rest => f.mass * (f.differences.map (cycleCap k)).sum + colorBound k rest

theorem squareSum_color_le {k : Int} (hk : 0 < k) (cs : List (List Int))
    (hv : ∀ xs ∈ cs, Valid k xs ∧ xs.sum = 0) :
    squareSum (cs.map circulation) ≤ (cs.map (cycleCap k)).sum := by
  induction cs with
  | nil => simp [squareSum]
  | cons xs cs ih =>
    have ⟨hv', hz⟩ := hv xs (by simp)
    have ht := ih (fun ys hy => hv ys (by simp [hy]))
    have hh : circulation xs * circulation xs ≤ cycleCap k xs := by
      simpa only [circulation, cycleCap, Rat.intCast_mul] using
        Rat.intCast_le_intCast.mpr (squared_circulation_bound hk hv' hz)
    simp only [squareSum, List.map_cons, List.sum_cons] at ht ⊢
    grind

theorem circulationsSecond_color_le {k : Int} (hk : 0 < k) (fs : List ColoredFiber)
    (hv : ∀ f ∈ fs, 0 ≤ f.mass ∧ ∀ xs ∈ f.differences, Valid k xs ∧ xs.sum = 0) :
    circulationsSecond (fs.map ColoredFiber.toFiber) ≤ colorBound k fs := by
  induction fs with
  | nil => exact Rat.le_refl
  | cons f fs ih =>
    have ⟨hw, hd⟩ := hv f (by simp)
    have ht := ih (fun g hg => hv g (by simp [hg]))
    have hh := Rat.mul_le_mul_of_nonneg_left (squareSum_color_le hk _ hd) hw
    simp only [colorBound, circulationsSecond, List.map_cons, expectation,
      ColoredFiber.toFiber] at ht ⊢
    grind

/-- No covariance premise: substituting the exact expected circulation
moment gives the strengthened bound for the normalized color-order law.
Consequently the minimum over orders also satisfies this bound. -/
theorem chromatic_variance_bound {k : Int} (hk : 0 < k)
    (n : Rat) (fs : List ColoredFiber)
    (hn : expectation (fs.map ColoredFiber.toFiber) (fun _ => 1) = 1)
    (hv : ∀ f ∈ fs, 0 ≤ f.mass ∧ ∀ xs ∈ f.differences, Valid k xs ∧ xs.sum = 0) :
    let law := fs.map ColoredFiber.toFiber
    4 * (excSecond n law - excMean n law * excMean n law) -
      (fixSecond law - fixMean law * fixMean law) ≤ colorBound k fs := by
  dsimp
  rw [variance_eq n _ hn]
  exact circulationsSecond_color_le hk fs hv

#print axioms moment_from_ascent_counts
#print axioms variance_eq
#print axioms chromatic_variance_bound
end OrientationLaw
end ExcedanceVariance
