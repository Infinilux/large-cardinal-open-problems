/-
Generalized torsion obstructs biorderability.

Source: `adjacent-math/rfrs-branch-groups/paper/BranchGroupsGeneralizedTorsion.md`
in Infinilux/xiaoti-kuangzuo, final paragraph of the proof.

Scope: only the abstract group-theoretic step is formalized.  If `G` carries a
linear order invariant under both left and right multiplication (encoded by
the `MulLeftMono`/`MulRightMono`/`MulLeftStrictMono`/`MulRightStrictMono`
classes), `y` commutes with `g ^ m` for some `m > 0`, and
`c = y⁻¹ * (g⁻¹ * y * g) ≠ 1`, we derive a contradiction: the product
`c * c^g * ⋯ * c^(g^(m-1))` telescopes to `y⁻¹ * y^(g^m) = 1`, but every
conjugate of `c` has the same sign as `c`, so the product is `> 1` if `c > 1`
and `< 1` if `c < 1`.  (Products are `List.prod` over `List.range m`, since
`G` is noncommutative.)

Not formalized: branch groups, rooted trees, rigid stabilizers, and the
construction of `g`, `y`, `m` with the stated properties.
-/
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Tactic.Group

namespace GeneralizedTorsion

variable {G : Type*} [Group G] [LinearOrder G]
  [MulLeftMono G] [MulRightMono G] [MulLeftStrictMono G] [MulRightStrictMono G]

/-- Conjugation preserves being `> 1` in a bi-invariant order. -/
theorem one_lt_conj {c : G} (hc : 1 < c) (a : G) : 1 < a⁻¹ * c * a := by
  have h1 : a⁻¹ * 1 * a < a⁻¹ * c * a :=
    mul_lt_mul_left (mul_lt_mul_right hc a⁻¹) a
  simpa using h1

/-- Conjugation preserves being `< 1` in a bi-invariant order. -/
theorem conj_lt_one {c : G} (hc : c < 1) (a : G) : a⁻¹ * c * a < 1 := by
  have h1 : a⁻¹ * c * a < a⁻¹ * 1 * a :=
    mul_lt_mul_left (mul_lt_mul_right hc a⁻¹) a
  simpa using h1

/-- A nonempty product of elements `> 1` is `> 1`. -/
theorem one_lt_prod_range {f : ℕ → G} (hf : ∀ i, 1 < f i) :
    ∀ m, 0 < m → 1 < ((List.range m).map f).prod := by
  intro m
  induction m with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | succ k ih =>
    intro _
    rw [List.range_succ, List.map_append, List.prod_append]
    simp only [List.map_singleton, List.prod_singleton]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk, hf 0]
    · have h := mul_lt_mul_of_lt_of_le (ih hk) (hf k).le
      simpa using h

/-- A nonempty product of elements `< 1` is `< 1`. -/
theorem prod_range_lt_one {f : ℕ → G} (hf : ∀ i, f i < 1) :
    ∀ m, 0 < m → ((List.range m).map f).prod < 1 := by
  intro m
  induction m with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | succ k ih =>
    intro _
    rw [List.range_succ, List.map_append, List.prod_append]
    simp only [List.map_singleton, List.prod_singleton]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk, hf 0]
    · calc ((List.range k).map f).prod * f k
          < 1 * f k := mul_lt_mul_left (ih hk) (f k)
        _ = f k := one_mul _
        _ < 1 := hf k

/-- The telescoping product of conjugates of `c = y⁻¹ * (g⁻¹ * y * g)`. -/
theorem prod_conj_eq (g y : G) (m : ℕ) :
    ((List.range m).map (fun i => (g ^ i)⁻¹ * (y⁻¹ * (g⁻¹ * y * g)) * g ^ i)).prod
      = y⁻¹ * ((g ^ m)⁻¹ * y * g ^ m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    simp only [List.map_singleton, List.prod_singleton]
    rw [pow_succ]
    group

/-- Main statement: in a biorderable group there is no generalized torsion
element of the form `c = y⁻¹ * (g⁻¹ * y * g)` with `y` commuting with `g ^ m`,
`m > 0`, and `c ≠ 1`. -/
theorem not_biorderable_of_generalized_torsion {g y : G} {m : ℕ} (hm : 0 < m)
    (hcomm : Commute y (g ^ m))
    (hc : y⁻¹ * (g⁻¹ * y * g) ≠ 1) : False := by
  set c := y⁻¹ * (g⁻¹ * y * g) with hc_def
  have hprod : ((List.range m).map (fun i => (g ^ i)⁻¹ * c * g ^ i)).prod = 1 := by
    simp only [hc_def]
    rw [prod_conj_eq]
    have h : (g ^ m)⁻¹ * y * g ^ m = y := by
      rw [mul_assoc, hcomm.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [h, inv_mul_cancel]
  rcases lt_trichotomy c 1 with hlt | heq | hgt
  · have h := prod_range_lt_one (fun i => conj_lt_one hlt (g ^ i)) m hm
    rw [hprod] at h
    exact lt_irrefl 1 h
  · exact hc heq
  · have h := one_lt_prod_range (fun i => one_lt_conj hgt (g ^ i)) m hm
    rw [hprod] at h
    exact lt_irrefl 1 h

end GeneralizedTorsion
