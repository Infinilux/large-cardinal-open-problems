/-
Formalization of §5 of `SharpSubspaceIncrease.md` (ball-covering-banach):
the ball covering number of `ℓ∞ⁿ` is exactly `2n`, in the two halves
stated there.

* Lower bound (`two_mul_le_card_of_cover`): any finite family of open
  balls, none containing the origin, whose union covers the unit sphere
  of `ℓ∞ⁿ = PiLp ⊤ (fun _ : Fin n => ℝ)` has at least `2n` balls.
  Proof as in the paper: each such ball contains at most one of the `2n`
  face centers `±e_i` (look at a coordinate where the center attains its
  sup norm), giving an injection from the face centers into the family.
* Upper bound (`exists_cover_card_eq`): the `2n` balls `B(±2e_i, 3/2)`
  cover the unit sphere and none contains the origin, since every unit
  vector has a coordinate equal to `±1` and is then at distance `≤ 1`
  from the corresponding `±2e_i`.

Not formalized: §§1–4 and the rest of §5 (the ambient space construction,
the sharp increase, optimality). No `sorry`, no custom axioms.
-/

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Card

namespace BallCoveringBanach

open Metric

variable {n : ℕ}

/-- The space `ℓ∞ⁿ`. -/
abbrev E (n : ℕ) := PiLp ⊤ (fun _ : Fin n => ℝ)

/-- Sign attached to a boolean: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

lemma sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by cases b <;> simp [sgn]

/-- The face center `±e_i`, indexed by `(i, b)`. -/
def pt (p : Fin n × Bool) : E n := PiLp.single ⊤ p.1 (sgn p.2)

lemma pt_apply_self (p : Fin n × Bool) : pt p p.1 = sgn p.2 :=
  PiLp.single_eq_same _ _ _

lemma pt_apply_of_ne {p : Fin n × Bool} {j : Fin n} (h : j ≠ p.1) :
    pt p j = 0 :=
  PiLp.single_eq_of_ne _ h _

/-- A coordinate is bounded by the sup norm. -/
lemma norm_apply_le (x : E n) (i : Fin n) : ‖x i‖ ≤ ‖x‖ := by
  rw [PiLp.norm_eq_ciSup]
  exact le_ciSup (f := fun i => ‖x i‖) (Finite.bddAbove_range _) i

/-- The sup norm is bounded by a bound on all coordinates. -/
lemma norm_le_of_forall [Nonempty (Fin n)] {x : E n} {C : ℝ}
    (h : ∀ i, ‖x i‖ ≤ C) : ‖x‖ ≤ C := by
  rw [PiLp.norm_eq_ciSup]
  exact ciSup_le h

lemma norm_pt (p : Fin n × Bool) : ‖pt p‖ = 1 := by
  haveI : Nonempty (Fin n) := ⟨p.1⟩
  apply le_antisymm
  · apply norm_le_of_forall
    intro j
    by_cases hj : j = p.1
    · subst hj; rw [pt_apply_self]; simp [abs_sgn]
    · rw [pt_apply_of_ne hj]; simp
  · have h := norm_apply_le (pt p) p.1
    rw [pt_apply_self] at h
    simpa [abs_sgn] using h

/-- Key step of the paper's lower bound: an open ball avoiding the origin
contains at most one face center.  Precisely, if `pt p` and `pt q` both
lie in `Metric.ball c r` and `0 ∉ Metric.ball c r`, then `p = q`. -/
lemma eq_of_mem_ball {c : E n} {r : ℝ} (h0 : (0 : E n) ∉ Metric.ball c r)
    {p q : Fin n × Bool} (hp : pt p ∈ Metric.ball c r)
    (hq : pt q ∈ Metric.ball c r) : p = q := by
  -- `r ≤ ‖c‖`, since the ball avoids the origin.
  have hr : r ≤ ‖c‖ := by
    by_contra h
    push Not at h
    apply h0
    rw [Metric.mem_ball, dist_comm, dist_zero_right]
    exact h
  -- A coordinate where `c` attains its sup norm.
  obtain ⟨j, hj⟩ : ∃ j, ‖c j‖ = ‖c‖ := by
    haveI : Nonempty (Fin n) := ⟨p.1⟩
    rw [PiLp.norm_eq_ciSup]
    exact exists_eq_ciSup_of_finite (f := fun i => ‖c i‖)
  -- Any face center in the ball sits at coordinate `j`, with sign
  -- matching the sign of `c j`.
  have key : ∀ s : Fin n × Bool, pt s ∈ Metric.ball c r →
      s.1 = j ∧ 0 < sgn s.2 * c j := by
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have hcoord : ‖(pt s - c) j‖ ≤ ‖pt s - c‖ := norm_apply_le _ _
    have hsub : (pt s - c) j = pt s j - c j := rfl
    rw [hsub] at hcoord
    have hlt : ‖pt s j - c j‖ < r := lt_of_le_of_lt hcoord hs
    constructor
    · by_contra hne
      have : pt s j = 0 := pt_apply_of_ne (Ne.symm hne)
      rw [this] at hlt
      simp only [zero_sub, norm_neg] at hlt
      rw [hj] at hlt
      exact absurd (lt_of_lt_of_le hlt hr) (lt_irrefl _)
    · have h1 : pt s j = sgn s.2 := by
        have hs1 : s.1 = j := by
          by_contra hne
          have hz : pt s j = 0 := pt_apply_of_ne (Ne.symm hne)
          rw [hz] at hlt
          simp only [zero_sub, norm_neg] at hlt
          rw [hj] at hlt
          exact absurd (lt_of_lt_of_le hlt hr) (lt_irrefl _)
        rw [← hs1]; exact pt_apply_self s
      rw [h1] at hlt
      -- `|sgn - c j| < r ≤ ‖c‖ = |c j|` forces `sgn * c j > 0`.
      have h2 : |sgn s.2 - c j| < |c j| := by
        have := lt_of_lt_of_le hlt hr
        rwa [← hj] at this
      by_contra hcon
      push Not at hcon
      have h3 : |c j| + 1 ≤ |sgn s.2 - c j| := by
        have hsq := sgn_sq s.2
        have h4 : (sgn s.2 - c j) ^ 2 = 1 - 2 * (sgn s.2 * c j) + (c j) ^ 2 := by
          linear_combination hsq
        have h5 : (|c j| + 1) ^ 2 ≤ (sgn s.2 - c j) ^ 2 := by
          rw [h4]
          have habs : (|c j| + 1) ^ 2 = (c j) ^ 2 + 2 * |c j| + 1 := by
            linear_combination sq_abs (c j)
          rw [habs]
          have : sgn s.2 * c j ≤ -|c j| := by
            by_cases hc : 0 ≤ c j
            · rw [abs_of_nonneg hc]
              have hs' : sgn s.2 = -1 ∨ sgn s.2 = 1 := by
                cases hb : s.2 <;> simp [sgn, hb]
              rcases hs' with h' | h' <;> rw [h'] at hcon ⊢ <;> linarith
            · push Not at hc
              rw [abs_of_neg hc]
              have hs' : sgn s.2 = -1 ∨ sgn s.2 = 1 := by
                cases hb : s.2 <;> simp [sgn, hb]
              rcases hs' with h' | h' <;> rw [h'] at hcon ⊢ <;> linarith
          linarith
        have h6 : (0:ℝ) ≤ |c j| + 1 := by positivity
        nlinarith [sq_nonneg (|sgn s.2 - c j| - (|c j| + 1)), abs_nonneg (sgn s.2 - c j),
          sq_abs (sgn s.2 - c j)]
      linarith [abs_nonneg (c j)]
  obtain ⟨hp1, hp2⟩ := key p hp
  obtain ⟨hq1, hq2⟩ := key q hq
  apply Prod.ext (hp1.trans hq1.symm)
  -- Both signs agree with the sign of `c j`, hence with each other.
  cases hb : p.2 <;> cases hb' : q.2 <;> simp_all [sgn] <;> linarith

/-- Lower bound: a finite family of open balls avoiding the origin and
covering the unit sphere of `ℓ∞ⁿ` has at least `2n` balls. -/
theorem two_mul_le_card_of_cover {ι : Type*} [Fintype ι]
    (c : ι → E n) (r : ι → ℝ)
    (h0 : ∀ k, (0 : E n) ∉ Metric.ball (c k) (r k))
    (hcover : ∀ x : E n, ‖x‖ = 1 → ∃ k, x ∈ Metric.ball (c k) (r k)) :
    2 * n ≤ Fintype.card ι := by
  classical
  -- Choose, for each face center, a ball containing it.
  have hex : ∀ p : Fin n × Bool, ∃ k, pt p ∈ Metric.ball (c k) (r k) :=
    fun p => hcover (pt p) (norm_pt p)
  choose φ hφ using hex
  have hinj : Function.Injective φ := by
    intro p q hpq
    apply eq_of_mem_ball (h0 (φ p)) (hφ p)
    rw [hpq]; exact hφ q
  have hcard := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
  omega

/-- Upper bound: the `2n` balls `B(±2e_i, 3/2)` cover the unit sphere of
`ℓ∞ⁿ`, and none of them contains the origin. -/
theorem exists_cover_card_eq :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → E n) (r : ι → ℝ),
      Fintype.card ι = 2 * n ∧
      (∀ k, (0 : E n) ∉ Metric.ball (c k) (r k)) ∧
      ∀ x : E n, ‖x‖ = 1 → ∃ k, x ∈ Metric.ball (c k) (r k) := by
  refine ⟨Fin n × Bool, inferInstance,
    fun p => PiLp.single ⊤ p.1 (2 * sgn p.2), fun _ => 3 / 2, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]
  · intro p hp
    rw [Metric.mem_ball, dist_comm, dist_zero_right] at hp
    dsimp only at hp
    have h := norm_apply_le (PiLp.single ⊤ p.1 (2 * sgn p.2) : E n) p.1
    rw [PiLp.single_eq_same] at h
    have h2 : ‖2 * sgn p.2‖ = 2 := by
      rw [Real.norm_eq_abs, abs_mul, abs_sgn]; norm_num
    rw [h2] at h
    linarith
  · intro x hx
    -- Some coordinate of `x` equals `±1`.
    obtain ⟨i, hi⟩ : ∃ i, ‖x i‖ = 1 := by
      by_cases hn : Nonempty (Fin n)
      · haveI := hn
        obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖x i‖)
        exact ⟨i, by rw [hi, ← PiLp.norm_eq_ciSup, hx]⟩
      · -- `n = 0`: then `x = 0`, contradicting `‖x‖ = 1`.
        exfalso
        haveI : IsEmpty (Fin n) := ⟨fun i => hn ⟨i⟩⟩
        rw [PiLp.norm_eq_ciSup] at hx
        simp at hx
    haveI : Nonempty (Fin n) := ⟨i⟩
    -- Choose the sign matching `x i`.
    have hxi : x i = 1 ∨ x i = -1 := by
      have : |x i| = 1 := by simpa using hi
      exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp this
    obtain ⟨b, hb⟩ : ∃ b : Bool, sgn b = x i := by
      rcases hxi with h | h
      · exact ⟨true, by simp [sgn, h]⟩
      · exact ⟨false, by simp [sgn, h]⟩
    refine ⟨(i, b), ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only
    have hle : ‖x - PiLp.single ⊤ i (2 * sgn b)‖ ≤ 1 := by
      apply norm_le_of_forall
      intro j
      have hsub : (x - PiLp.single ⊤ i (2 * sgn b) : E n) j
          = x j - (PiLp.single ⊤ i (2 * sgn b) : E n) j := rfl
      rw [hsub]
      by_cases hj : j = i
      · rw [hj, PiLp.single_eq_same, hb]
        have : ‖x i - 2 * x i‖ = 1 := by
          rw [show x i - 2 * x i = -(x i) by ring, norm_neg]
          exact hi
        rw [this]
      · rw [PiLp.single_eq_of_ne _ hj]
        simp only [sub_zero]
        have := norm_apply_le x j
        rwa [hx] at this
    linarith

/-- `b(ℓ∞ⁿ) = 2n`, packaged: `2n` balls suffice, and no smaller finite
family of origin-avoiding open balls covers the unit sphere. -/
theorem ball_covering_number_linfty :
    (∃ (ι : Type) (_ : Fintype ι) (c : ι → E n) (r : ι → ℝ),
      Fintype.card ι = 2 * n ∧
      (∀ k, (0 : E n) ∉ Metric.ball (c k) (r k)) ∧
      ∀ x : E n, ‖x‖ = 1 → ∃ k, x ∈ Metric.ball (c k) (r k)) ∧
    ∀ (ι : Type) [Fintype ι] (c : ι → E n) (r : ι → ℝ),
      (∀ k, (0 : E n) ∉ Metric.ball (c k) (r k)) →
      (∀ x : E n, ‖x‖ = 1 → ∃ k, x ∈ Metric.ball (c k) (r k)) →
      2 * n ≤ Fintype.card ι :=
  ⟨exists_cover_card_eq, fun _ _ c r h0 hc => two_mul_le_card_of_cover c r h0 hc⟩

end BallCoveringBanach
