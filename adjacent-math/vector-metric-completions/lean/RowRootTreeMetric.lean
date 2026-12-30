/-
Row-root tree distance from `UniversalNetCompletion.md`
(adjacent-math/vector-metric-completions), the construction in
"Necessity of CIP without lattice operations".

Scope: only the verification that the displayed distance is an
`E`-valued vector metric.  The completion argument (o3-Cauchy row
nets, limits `y_n`, `y`, and the contradiction with failure of
(CIP)) and the (SOC)+(SDP)+(CIP) characterization are NOT
formalized here.

The paper's space is `X = {(n, γ) : n ≥ 1, γ ∈ Γ}` with
`d((n,γ),(n,γ)) = 0`, distinct leaves in row `n` at distance
`n (a_γ + a_η)`, and for `m ≠ n`
`d((n,γ),(m,η)) = n a_γ + e/n + e/m + m a_η`,
where `E` is an ordered vector space, each `a_γ > 0` and `e > 0`.
Only the ordered additive group structure of `E` is used, and the
leaf heights `n a_γ` and row heights `e/n` are abstracted to
arbitrary positive elements `H n γ` and `r n`; the paper's
distance is recovered as `paperDist` below (with `r` abstract,
since `e / n` needs the vector-space structure).
-/
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic

open Classical

namespace RowRootTree

variable {E ι Γ : Type*} [AddCommGroup E] [PartialOrder E]
  [IsOrderedAddMonoid E]

/-- Leaves of the row-root tree: row index and leaf index. -/
abbrev Leaf (ι Γ : Type*) := ι × Γ

/-- The row-root tree distance with leaf heights `H` and row
heights `r`: diagonal `0`; distinct leaves pay both leaf heights,
plus both row heights when the rows differ. -/
noncomputable def dist (H : ι → Γ → E) (r : ι → E) (x y : Leaf ι Γ) : E :=
  if x = y then 0
  else H x.1 x.2 + H y.1 y.2 + (if x.1 = y.1 then 0 else r x.1 + r y.1)

variable {H : ι → Γ → E} {r : ι → E}

theorem dist_self (x : Leaf ι Γ) : dist H r x x = 0 := by
  simp [dist]

theorem dist_nonneg (hH : ∀ n γ, 0 < H n γ) (hr : ∀ n, 0 < r n) (x y : Leaf ι Γ) : 0 ≤ dist H r x y := by
  unfold dist
  split
  · exact le_rfl
  · apply add_nonneg
    · exact add_nonneg (hH x.1 x.2).le (hH y.1 y.2).le
    · split
      · exact le_rfl
      · exact add_nonneg (hr x.1).le (hr y.1).le

theorem dist_comm (x y : Leaf ι Γ) : dist H r x y = dist H r y x := by
  unfold dist
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := fun hh => h hh.symm
    rw [if_neg h, if_neg h']
    by_cases hrow : x.1 = y.1
    · rw [if_pos hrow, if_pos hrow.symm]; abel
    · have hrow' : y.1 ≠ x.1 := fun hh => hrow hh.symm
      rw [if_neg hrow, if_neg hrow']; abel

theorem dist_eq_zero_iff (hH : ∀ n γ, 0 < H n γ) (hr : ∀ n, 0 < r n) {x y : Leaf ι Γ} :
    dist H r x y = 0 ↔ x = y := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < dist H r x y := by
      unfold dist
      rw [if_neg hne]
      have h1 : 0 < H x.1 x.2 + H y.1 y.2 :=
        add_pos (hH x.1 x.2) (hH y.1 y.2)
      have h2 : 0 ≤ (if x.1 = y.1 then (0 : E) else r x.1 + r y.1) := by
        split
        · exact le_rfl
        · exact add_nonneg (hr x.1).le (hr y.1).le
      exact add_pos_of_pos_of_nonneg h1 h2
    rw [h] at hpos
    exact lt_irrefl 0 hpos
  · intro h; subst h; exact dist_self x

/-- The row-height contribution satisfies the triangle inequality
on its own: going from row `x.1` to row `z.1` via row `y.1` never
saves row height. -/
private theorem row_extra_le (hr : ∀ n, 0 < r n) (x y z : Leaf ι Γ) :
    (if x.1 = z.1 then (0 : E) else r x.1 + r z.1)
      ≤ (if x.1 = y.1 then (0 : E) else r x.1 + r y.1)
        + (if y.1 = z.1 then (0 : E) else r y.1 + r z.1) := by
  by_cases hxz : x.1 = z.1
  · rw [if_pos hxz]
    apply add_nonneg <;> split
    · exact le_rfl
    · exact add_nonneg (hr _).le (hr _).le
    · exact le_rfl
    · exact add_nonneg (hr _).le (hr _).le
  · rw [if_neg hxz]
    by_cases hxy : x.1 = y.1
    · have hyz : y.1 ≠ z.1 := fun hh => hxz (hxy.trans hh)
      rw [if_pos hxy, if_neg hyz, ← hxy]
      simp
    · by_cases hyz : y.1 = z.1
      · rw [if_neg hxy, if_pos hyz, hyz]
        simp
      · rw [if_neg hxy, if_neg hyz]
        have hpos : (0 : E) ≤ r y.1 + r y.1 :=
          add_nonneg (hr _).le (hr _).le
        have : r x.1 + r z.1 ≤ r x.1 + r z.1 + (r y.1 + r y.1) :=
          le_add_of_nonneg_right hpos
        calc r x.1 + r z.1 ≤ r x.1 + r z.1 + (r y.1 + r y.1) := this
          _ = (r x.1 + r y.1) + (r y.1 + r z.1) := by abel

theorem dist_triangle (hH : ∀ n γ, 0 < H n γ) (hr : ∀ n, 0 < r n) (x y z : Leaf ι Γ) :
    dist H r x z ≤ dist H r x y + dist H r y z := by
  by_cases hxz : x = z
  · subst hxz
    rw [dist_self]
    exact add_nonneg (dist_nonneg hH hr x y) (dist_nonneg hH hr y x)
  by_cases hxy : x = y
  · subst hxy
    rw [dist_self, zero_add]
  by_cases hyz : y = z
  · subst hyz
    rw [dist_self, add_zero]
  unfold dist
  rw [if_neg hxz, if_neg hxy, if_neg hyz]
  have hmid : (0 : E) ≤ H y.1 y.2 + H y.1 y.2 :=
    add_nonneg (hH _ _).le (hH _ _).le
  have hrow := row_extra_le hr x y z
  have key : H x.1 x.2 + H z.1 z.2
        + (if x.1 = z.1 then (0 : E) else r x.1 + r z.1)
      ≤ (H x.1 x.2 + H z.1 z.2 + (H y.1 y.2 + H y.1 y.2))
        + ((if x.1 = y.1 then (0 : E) else r x.1 + r y.1)
          + (if y.1 = z.1 then (0 : E) else r y.1 + r z.1)) := by
    apply add_le_add _ hrow
    exact le_add_of_nonneg_right hmid
  calc H x.1 x.2 + H z.1 z.2
        + (if x.1 = z.1 then (0 : E) else r x.1 + r z.1)
      ≤ (H x.1 x.2 + H z.1 z.2 + (H y.1 y.2 + H y.1 y.2))
        + ((if x.1 = y.1 then (0 : E) else r x.1 + r y.1)
          + (if y.1 = z.1 then (0 : E) else r y.1 + r z.1)) := key
    _ = (H x.1 x.2 + H y.1 y.2
          + (if x.1 = y.1 then (0 : E) else r x.1 + r y.1))
        + (H y.1 y.2 + H z.1 z.2
          + (if y.1 = z.1 then (0 : E) else r y.1 + r z.1)) := by abel

/-- The four vector-metric axioms, packaged. -/
theorem isVectorMetric (hH : ∀ n γ, 0 < H n γ) (hr : ∀ n, 0 < r n) :
    (∀ x y : Leaf ι Γ, 0 ≤ dist H r x y)
      ∧ (∀ x y : Leaf ι Γ, dist H r x y = dist H r y x)
      ∧ (∀ x y z : Leaf ι Γ,
          dist H r x z ≤ dist H r x y + dist H r y z)
      ∧ (∀ x y : Leaf ι Γ, dist H r x y = 0 ↔ x = y) :=
  ⟨dist_nonneg hH hr, dist_comm, dist_triangle hH hr,
    fun _ _ => dist_eq_zero_iff hH hr⟩

/-! ## The paper's distance -/

variable {a : Γ → E}

/-- The paper's distance on `X = {(n, γ) : n ≥ 1, γ ∈ Γ}`:
leaf height `n • a γ`, row height `r n` (the paper's `e / n`,
abstracted since division needs the vector-space structure). -/
noncomputable def paperDist (a : Γ → E) (r : ℕ+ → E) :
    Leaf ℕ+ Γ → Leaf ℕ+ Γ → E :=
  dist (fun n γ => (n : ℕ) • a γ) r

theorem paperDist_apply {r : ℕ+ → E} (x y : Leaf ℕ+ Γ) :
    paperDist a r x y
      = if x = y then 0
        else (x.1 : ℕ) • a x.2 + (y.1 : ℕ) • a y.2
          + (if x.1 = y.1 then 0 else r x.1 + r y.1) := by
  by_cases hx : x = y
  · simp [paperDist, dist, hx]
  · by_cases hrw : x.1 = y.1 <;> simp [paperDist, dist, hx, hrw]

theorem paperDist_isVectorMetric (ha : ∀ γ, 0 < a γ) {r : ℕ+ → E} (hr : ∀ n, 0 < r n) :
    (∀ x y : Leaf ℕ+ Γ, 0 ≤ paperDist a r x y)
      ∧ (∀ x y : Leaf ℕ+ Γ, paperDist a r x y = paperDist a r y x)
      ∧ (∀ x y z : Leaf ℕ+ Γ,
          paperDist a r x z ≤ paperDist a r x y + paperDist a r y z)
      ∧ (∀ x y : Leaf ℕ+ Γ, paperDist a r x y = 0 ↔ x = y) :=
  isVectorMetric
    (fun n γ => nsmul_pos (ha γ) (Nat.pos_iff_ne_zero.mp n.pos)) hr

end RowRootTree
