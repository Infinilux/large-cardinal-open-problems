/-
Formalization of one self-contained step from §3 of
`adjacent-math/translucent-word-automata/paper/IndependentNonSemilinearity.md`
in Infinilux/xiaoti-kuangzuo: "An independent deterministic translucent-word
automaton with a nonsemilinear language".

What is formalized here:
  The semilinearity obstruction used at the end of §3.  A semilinear subset
  `S ⊆ ℕ × ℕ` (a finite union of linear sets `b + ℕ`-span of finitely many
  generators) whose fibers `{N | (k, N) ∈ S}` are all finite admits a linear
  upper bound: there are constants `C D` with `N ≤ C * k + D` for every
  `(k, N) ∈ S`.  The proof follows the paper: a generator `(0, h)` with
  `h > 0` would make one fiber infinite, so every generator `(g, h)` with
  `g = 0` has `h = 0`; for generators with `g > 0` a common constant `C`
  dominates every `h / g`.  As a corollary, no semilinear set with finite
  fibers contains every `(k, 2 ^ k)`, which is the contradiction the paper
  derives from the bound `N ≤ 2 ^ k` on accepted words with one `#` together
  with acceptance of `(ab) ^ (2 ^ k) (cd) ^ k #`.

What is NOT formalized here:
  The automaton itself, its transition/translucency table, determinism, the
  one-separator restriction (§1), the halving-round computation (§2), the
  bound `N ≤ 2 ^ k` and acceptance of `(ab) ^ (2 ^ k) (cd) ^ k #` for the
  actual machine, Parikh images, and closure of semilinear sets under
  intersection with `# = 1` and projection.  Only the abstract
  finite-fiber semilinear bound and its exponential corollary are proved.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace TranslucentWordAutomata

open Finset

/-- A linear subset of `ℕ × ℕ`: a base point plus all `ℕ`-linear combinations
of finitely many generators. -/
def LinearSet (b : ℕ × ℕ) (P : Finset (ℕ × ℕ)) : Set (ℕ × ℕ) :=
  {p | ∃ f : ℕ × ℕ → ℕ, (∀ g, g ∉ P → f g = 0) ∧
    p = b + ∑ g ∈ P, f g • g}

/-- A semilinear subset of `ℕ × ℕ`: a finite union of linear sets, recorded as
a finite set of (base point, generator set) pairs. -/
def Semilinear (S : Set (ℕ × ℕ)) : Prop :=
  ∃ s : Finset ((ℕ × ℕ) × Finset (ℕ × ℕ)),
    S = {p | ∃ d ∈ s, p ∈ LinearSet d.1 d.2}

/-- Coordinates of a point of a linear set, split as base plus generator
contributions. -/
private lemma linearSet_coords {b : ℕ × ℕ} {P : Finset (ℕ × ℕ)}
    {p : ℕ × ℕ} (hp : p ∈ LinearSet b P) :
    ∃ f : ℕ × ℕ → ℕ, (∀ g, g ∉ P → f g = 0) ∧
      p.1 = b.1 + ∑ g ∈ P, f g * g.1 ∧
      p.2 = b.2 + ∑ g ∈ P, f g * g.2 := by
  obtain ⟨f, hf, rfl⟩ := hp
  have hfst : ∀ (P : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ),
      (∑ g ∈ P, f g • g).1 = ∑ g ∈ P, f g * g.1 := by
    intro P f
    induction P using Finset.induction with
    | empty => simp
    | insert a P ha ih => simp [Finset.sum_insert ha, ih, nsmul_eq_mul]
  have hsnd : ∀ (P : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ),
      (∑ g ∈ P, f g • g).2 = ∑ g ∈ P, f g * g.2 := by
    intro P f
    induction P using Finset.induction with
    | empty => simp
    | insert a P ha ih => simp [Finset.sum_insert ha, ih, nsmul_eq_mul]
  refine ⟨f, hf, ?_, ?_⟩
  · simp only [Prod.fst_add, hfst]
  · simp only [Prod.snd_add, hsnd]

/-- Main bound (§3 of the paper): a semilinear set with all fibers finite has
a linear upper bound on the second coordinate in terms of the first. -/
theorem semilinear_finite_fibers_linear_bound {S : Set (ℕ × ℕ)}
    (hS : Semilinear S)
    (hfib : ∀ k, {N | (k, N) ∈ S}.Finite) :
    ∃ C D, ∀ k N, (k, N) ∈ S → N ≤ C * k + D := by
  obtain ⟨s, rfl⟩ := hS
  -- `C` dominates the second coordinate of every generator; `D` dominates
  -- the second coordinate of every base point.  Sums avoid `max'` side goals.
  refine ⟨∑ d ∈ s, ∑ g ∈ d.2, g.2, ∑ d ∈ s, d.1.2, ?_⟩
  -- Key step from the paper: a generator `(0, h)` must have `h = 0`,
  -- otherwise the fiber over the base point's first coordinate is infinite.
  have hgen : ∀ d ∈ s, ∀ g ∈ d.2, g.1 = 0 → g.2 = 0 := by
    intro d hd g hg hg1
    by_contra hg2
    have hg2' : 0 < g.2 := Nat.pos_of_ne_zero hg2
    obtain ⟨M, hM⟩ := Set.Finite.bddAbove (hfib d.1.1)
    -- The point obtained by using generator `g` exactly `M + 1` times lies
    -- in the fiber over `d.1.1` and exceeds the bound `M`.
    have hmem : d.1.2 + (M + 1) * g.2 ∈ {N | (d.1.1, N) ∈
        {p | ∃ d ∈ s, p ∈ LinearSet d.1 d.2}} := by
      refine ⟨d, hd, fun x => if x = g then M + 1 else 0, ?_, ?_⟩
      · intro x hx
        by_cases h : x = g
        · subst h; exact absurd hg hx
        · simp [h]
      · have hsum : ∑ x ∈ d.2, (if x = g then M + 1 else 0) • x
            = (M + 1) • g := by
          rw [Finset.sum_eq_single g]
          · simp
          · intro x _ hxg; simp [hxg]
          · intro h; exact absurd hg h
        rw [hsum]
        ext <;> simp [hg1, nsmul_eq_mul, mul_comm]
    have hle := hM hmem
    have h1 : M + 1 ≤ (M + 1) * g.2 :=
      Nat.le_mul_of_pos_right _ hg2'
    omega
  intro k N hkN
  obtain ⟨d, hd, hdmem⟩ := hkN
  obtain ⟨f, _hf, hk, hN⟩ := linearSet_coords hdmem
  simp only [] at hk hN
  -- Each generator contribution to `N` is at most `C` times its
  -- contribution to `k`.
  have hterm : ∀ g ∈ d.2, f g * g.2
      ≤ (∑ d' ∈ s, ∑ g' ∈ d'.2, g'.2) * (f g * g.1) := by
    intro g hg
    by_cases hg1 : g.1 = 0
    · rw [hgen d hd g hg hg1]; simp
    · have hCle : g.2 ≤ ∑ d' ∈ s, ∑ g' ∈ d'.2, g'.2 :=
        le_trans (Finset.single_le_sum
            (fun x _ => Nat.zero_le x.2) hg)
          (Finset.single_le_sum
            (fun x _ => Nat.zero_le (∑ g' ∈ x.2, g'.2)) hd)
      calc f g * g.2 ≤ f g * ((∑ d' ∈ s, ∑ g' ∈ d'.2, g'.2) * g.1) := by
            apply Nat.mul_le_mul_left
            calc g.2 ≤ (∑ d' ∈ s, ∑ g' ∈ d'.2, g'.2) * 1 := by
                      simpa using hCle
              _ ≤ (∑ d' ∈ s, ∑ g' ∈ d'.2, g'.2) * g.1 :=
                      Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hg1)
        _ = (∑ d' ∈ s, ∑ g' ∈ d'.2, g'.2) * (f g * g.1) := by ring
  have hsum_le : ∑ g ∈ d.2, f g * g.2
      ≤ (∑ d' ∈ s, ∑ g' ∈ d'.2, g'.2) * (∑ g ∈ d.2, f g * g.1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hDle : d.1.2 ≤ ∑ d' ∈ s, d'.1.2 :=
    Finset.single_le_sum (fun x _ => Nat.zero_le x.1.2) hd
  -- `k` and `N` here are the coordinates of the point `(k, N)`.
  have hk' : k = d.1.1 + ∑ g ∈ d.2, f g * g.1 := hk
  have hN' : N = d.1.2 + ∑ g ∈ d.2, f g * g.2 := hN
  calc N = d.1.2 + ∑ g ∈ d.2, f g * g.2 := hN'
    _ ≤ (∑ d' ∈ s, d'.1.2)
        + (∑ d' ∈ s, ∑ g' ∈ d'.2, g'.2) * (∑ g ∈ d.2, f g * g.1) :=
        Nat.add_le_add hDle hsum_le
    _ ≤ (∑ d' ∈ s, ∑ g' ∈ d'.2, g'.2) * k + ∑ d' ∈ s, d'.1.2 := by
        rw [hk', Nat.mul_add]
        omega

/-- Elementary exponential lower bound: `k ^ 2 ≤ 2 ^ k` for `k ≥ 4`. -/
private lemma sq_le_two_pow : ∀ k, 4 ≤ k → k ^ 2 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
    calc (n + 1) ^ 2 ≤ 2 * n ^ 2 := h1
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- Corollary (the contradiction closing §3): no semilinear set with finite
fibers contains every point `(k, 2 ^ k)`. -/
theorem not_semilinear_finite_fibers_contains_exp {S : Set (ℕ × ℕ)}
    (hS : Semilinear S)
    (hfib : ∀ k, {N | (k, N) ∈ S}.Finite) :
    ¬ ∀ k, (k, 2 ^ k) ∈ S := by
  intro hexp
  obtain ⟨C, D, hbound⟩ := semilinear_finite_fibers_linear_bound hS hfib
  set k := max 4 (C + D + 1) with hk
  have hk4 : 4 ≤ k := le_max_left _ _
  have hkCD : C + D + 1 ≤ k := le_max_right _ _
  have h1 : 2 ^ k ≤ C * k + D := hbound k (2 ^ k) (hexp k)
  have h2 : k ^ 2 ≤ 2 ^ k := sq_le_two_pow k hk4
  have h3 : C * k + D < k ^ 2 := by
    have hkpos : 0 < k := by omega
    calc C * k + D ≤ C * k + D * k := by
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_right D hkpos) _
      _ = (C + D) * k := by ring
      _ < k * k := (Nat.mul_lt_mul_right hkpos).mpr (by omega)
      _ = k ^ 2 := by ring
  omega

end TranslucentWordAutomata
