import Lean

/-! Exact certificate for the k = 10 rational pentagon in
`../paper/Conjecture1Counterexample.md`. All finite checks reduce in the kernel. -/
open Std Lean.Grind
namespace Popoviciu
universe u
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Integer homogeneous point (a,b,c) or linear form ax+by+cz. -/
structure HTriple where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq

def next (i : Fin 5) : Fin 5 := ⟨(i.val + 1) % 5, by omega⟩

def cross (p q : HTriple) : HTriple :=
  ⟨p.b*q.c - p.c*q.b, p.c*q.a - p.a*q.c, p.a*q.b - p.b*q.a⟩

def dot (l p : HTriple) : Int := l.a*p.a + l.b*p.b + l.c*p.c

def outer (i : Fin 5) : HTriple :=
  ([⟨3,-2,1⟩, ⟨2,0,1⟩, ⟨0,2,1⟩, ⟨-2,3,1⟩, ⟨0,0,1⟩] : List HTriple).get i

/-- Homogeneous coordinates of (A + 10 B)/11 on the oriented side AB. -/
def divisionPoint (i : Fin 5) : HTriple :=
  let p := outer i
  let q := outer (next i)
  ⟨p.a + 10*q.a, p.b + 10*q.b, 11⟩

def innerLine (i : Fin 5) : HTriple :=
  ([⟨-42,-31,64⟩, ⟨-16,-21,32⟩, ⟨19,-2,4⟩, ⟨53,52,-50⟩, ⟨2,23,0⟩] :
    List HTriple).get i

def inner (i : Fin 5) : HTriple :=
  ([⟨176,160,193⟩, ⟨-20,672,431⟩, ⟨-54,581,547⟩, ⟨230,-20,223⟩,
    ⟨184,-16,113⟩] : List HTriple).get i

def outerEdge (i : Fin 5) : HTriple := cross (outer i) (outer (next i))

/-- Strict oriented edge test for a counterclockwise polygon in positive homogeneous coordinates. -/
def StrictCCW (w : Fin 5 → HTriple) : Prop :=
  (∀ i, 0 < (w i).c) ∧
    ∀ i j, j ≠ i → j ≠ next i → 0 < dot (cross (w i) (w (next i))) (w j)

theorem outer_strict : StrictCCW outer := by
  unfold StrictCCW
  decide +kernel

theorem inner_strict : StrictCCW inner := by
  unfold StrictCCW
  decide +kernel

theorem exact_line_formation :
    ∀ i : Fin 5,
      dot (innerLine i) (outer i) = 0 ∧
      dot (innerLine i) (divisionPoint (next i)) = 0 ∧
      ((cross (outer i) (divisionPoint (next i))).a ≠ 0 ∨
        (cross (outer i) (divisionPoint (next i))).b ≠ 0) ∧
      ((innerLine i).a ≠ 0 ∨ (innerLine i).b ≠ 0) := by decide +kernel

theorem transverse_adjacent_lines :
    ∀ i : Fin 5, (cross (innerLine i) (innerLine (next i))).c ≠ 0 := by
  decide +kernel

/-- V_i is the intersection of line i and line i+1; there are no other incidences. -/
theorem inner_support :
    ∀ i j : Fin 5,
      (i = j ∨ i = next j → dot (innerLine i) (inner j) = 0) ∧
      (i ≠ j → i ≠ next j → 0 < dot (innerLine i) (inner j)) := by
  decide +kernel

theorem strict_inner_containment :
    ∀ i j : Fin 5, 0 < dot (outerEdge i) (inner j) := by decide +kernel

def affine (p : HTriple) : Rat × Rat :=
  (Rat.ofInt p.a / Rat.ofInt p.c, Rat.ofInt p.b / Rat.ofInt p.c)

theorem division_affine :
    ∀ i : Fin 5,
      let p := affine (outer i)
      let q := affine (outer (next i))
      let d := affine (divisionPoint i)
      d.1 - p.1 = 10 * (q.1 - d.1) ∧ d.2 - p.2 = 10 * (q.2 - d.2) := by
  decide +kernel

def wedge (p q : HTriple) : Rat :=
  let p' := affine p
  let q' := affine q
  p'.1 * q'.2 - p'.2 * q'.1

def doubledArea (w : Fin 5 → HTriple) : Rat :=
  ((List.finRange 5).map fun i => wedge (w i) (w (next i))).sum

def areaRatio : Rat := doubledArea inner / doubledArea outer

theorem doubled_outer_area : doubledArea outer = 12 := by decide +kernel

theorem doubled_inner_area :
    doubledArea inner = (2244216111658 : Rat) / 1146582244099 := by decide +kernel

theorem area_ratio_exact :
    areaRatio = (1122108055829 : Rat) / 6879493464594 := by decide +kernel

theorem area_ratio_strict : (4 : Rat) / 25 < areaRatio := by decide +kernel

def clearedSourcePoly {R : Type u} [CommRing R] (k z : R) : R :=
  (k + 1)^6 * z^3 + (11*k^2 + 5*k - 3) * (k + 1)^4 * z^2 -
    (k^4 + 10*k^3 + 19*k^2 + 10*k - 3) * (k + 1)^2 * z +
      (k^3 + 8*k^2 + 5*k - 1)

def shifted {R : Type u} [CommRing R] (t : R) : R :=
  t*t*t + 30127*(t*t) + 14712043*t + 205468829

theorem shift_identity {R : Type u} [CommRing R] (z : R) :
    (25:R)^3 * clearedSourcePoly 10 z = shifted (3025*z - 484) := by
  unfold clearedSourcePoly shifted
  grind

section Ordered
variable {R : Type u} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

theorem shifted_pos {t : R} (h : 0 ≤ t) : 0 < shifted t := by
  have ht2 : 0 ≤ t*t := OrderedRing.mul_nonneg h h
  have ht3 : 0 ≤ t*t*t := OrderedRing.mul_nonneg ht2 h
  have h2 : 0 ≤ (30127:R)* (t*t) :=
    OrderedRing.mul_nonneg (OrderedRing.ofNat_nonneg 30127) ht2
  have h1 : 0 ≤ (14712043:R)*t :=
    OrderedRing.mul_nonneg (OrderedRing.ofNat_nonneg 14712043) h
  have h0 : (0:R) < 205468829 := by grind
  grind [shifted]

theorem root_below_cutoff {z : R} (h : clearedSourcePoly 10 z = 0) :
    3025 * z < 484 := by
  by_cases hlt : 3025 * z < 484
  · exact hlt
  have hnot : 484 ≤ 3025 * z := by grind
  have ht : 0 ≤ 3025*z - 484 := OrderedAdd.sub_nonneg_iff.mpr hnot
  have hpos := shifted_pos ht
  rw [← shift_identity, h, Semiring.mul_zero] at hpos
  grind

theorem rational_area_exceeds_any_root {z : R} (h : clearedSourcePoly 10 z = 0) :
    6879493464594 * z < 1122108055829 := by
  have h' := root_below_cutoff h
  grind
end Ordered

/-- The polynomial P_k from equation (7) in Mabry–Nikonorov. -/
def sourcePoly {R : Type u} [Field R] (k z : R) : R :=
  z^3 + ((11*k^2 + 5*k - 3) * z^2)/(k + 1)^2 -
    ((k^4 + 10*k^3 + 19*k^2 + 10*k - 3) * z)/(k + 1)^4 +
    (k^3 + 8*k^2 + 5*k - 1)/(k + 1)^6

section Field
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

theorem eq7_clear_10 (z : R) :
    (11:R)^6 * sourcePoly 10 z = clearedSourcePoly 10 z := by
  have h11 : (11:R) ≠ 0 := by grind
  unfold sourcePoly clearedSourcePoly
  grind

/-- Any root of P_10 lies strictly below the exact rational area ratio. -/
theorem explicit_ratio_exceeds_every_root {z : R} (root : sourcePoly 10 z = 0) :
    z < (1122108055829 : R) / 6879493464594 := by
  have h : clearedSourcePoly 10 z = 0 := by
    rw [← eq7_clear_10, root, Semiring.mul_zero]
  have hlin := rational_area_exceeds_any_root h
  have hd : (0:R) ≤ 6879493464594 := by grind
  have hdne : (6879493464594:R) ≠ 0 := by grind
  have heq : (6879493464594:R) * (1122108055829 / 6879493464594) = 1122108055829 := by
    grind
  by_cases hlt : z < (1122108055829 : R) / 6879493464594
  · exact hlt
  have hle : (1122108055829 : R) / 6879493464594 ≤ z := by grind
  have hbad := OrderedRing.mul_le_mul_of_nonneg_left hle hd
  rw [heq] at hbad
  grind

end Field

theorem k10_checked_counterexample {z : Rat} (root : sourcePoly 10 z = 0) :
    z < areaRatio := by
  rw [area_ratio_exact]
  exact explicit_ratio_exceeds_every_root root

#print axioms outer_strict
#print axioms inner_strict
#print axioms exact_line_formation
#print axioms transverse_adjacent_lines
#print axioms inner_support
#print axioms strict_inner_containment
#print axioms division_affine
#print axioms doubled_outer_area
#print axioms doubled_inner_area
#print axioms area_ratio_exact
#print axioms area_ratio_strict
#print axioms explicit_ratio_exceeds_every_root
#print axioms k10_checked_counterexample

end Popoviciu

