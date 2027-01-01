/-
Formalization of §1 (offset q = 1 case) of
`problems/ding-defective-moduli/paper/DefectiveModuli.md`
("Defective moduli for Fibonacci-weighted block differences").

Scope: for m ≥ 2, with B(k) = Σⱼ Fⱼ kⱼ (mod m) over the base-m digits
kⱼ of k, R_m = {Fⱼ mod m : j ≥ 0} and
Δ_m(q) = {B(k+q) − B(k) : k ≥ 0} ⊆ ℤ/mℤ, we prove the offset-1
specialization of formula (1):

  Δ_m(1) = B(1) − F₂ + R_m        (= R_m − 1, since B(1) = F₀ = 0, F₂ = 1),

and the equivalence of statements 2 and 3 of §1:

  Δ_m(1) = ℤ/mℤ  ⟺  R_m = ℤ/mℤ.

General q formula (1), equivalence of statements 1-3 and §3 consequences are in
`GeneralFormula.lean`; Burr's modulus classification (2) (statement 4) is proved
from scratch in `BurrPrime.lean`, `BurrThree.lean`, `BurrFive.lean`, assembled in
`DdMain.lean` (`dd_main`).

The proof follows the paper's increment computation: if t is the number
of trailing digits m−1 of k, then B(k+1) − B(k) = F_{t+2} − 1; every t
is realized by k = m^t − 1; and {F_{t+2} mod m : t ≥ 0} = R_m by pure
periodicity of the Fibonacci sequence modulo m.
-/
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

namespace DingDefective

variable {m : ℕ}

/-- The `j`-th base-`m` digit of `k`. -/
def digit (m k j : ℕ) : ℕ := k / m ^ j % m

/-- Generalized block sum with Fibonacci weights shifted by `s`:
`Bgen s m k = Σⱼ digitⱼ(k) · F_{j+s}` in `ZMod m`.
The paper's `B` is `Bgen 0`. The sum is finite since digits vanish
for `j ≥ k + 2` (as `m ≥ 2`). -/
def Bgen (s m k : ℕ) : ZMod m :=
  ∑ j ∈ Finset.range (k + 2), (digit m k j : ZMod m) * (Nat.fib (j + s) : ZMod m)

/-- The paper's `B(k) = Σⱼ Fⱼ kⱼ (mod m)`. -/
def B (m k : ℕ) : ZMod m := Bgen 0 m k

/-- The Pisano residue image `R_m = {Fⱼ mod m : j ≥ 0}`. -/
def R (m : ℕ) : Set (ZMod m) := Set.range fun j => (Nat.fib j : ZMod m)

/-- `Δ_m(q) = {B(k+q) − B(k) : k ≥ 0}`. -/
def Δ (m q : ℕ) : Set (ZMod m) := Set.range fun k => B m (k + q) - B m k

lemma digit_lt (hm : 2 ≤ m) (k j : ℕ) : digit m k j < m :=
  Nat.mod_lt _ (by omega)

lemma digit_eq_zero (hm : 2 ≤ m) {k j : ℕ} (hj : k + 2 ≤ j) : digit m k j = 0 := by
  have h1 : k < 2 ^ (k + 2) := by
    calc k < 2 ^ k := Nat.lt_two_pow_self
    _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (2 : ℕ) ^ (k + 2) ≤ m ^ j :=
    le_trans (Nat.pow_le_pow_left hm _) (Nat.pow_le_pow_right (by omega) hj)
  unfold digit
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le h1 h2), Nat.zero_mod]

/-- The defining sum may be extended to any larger range. -/
lemma Bgen_eq_sum (hm : 2 ≤ m) (s k N : ℕ) (hN : k + 2 ≤ N) :
    Bgen s m k = ∑ j ∈ Finset.range N, (digit m k j : ZMod m) * (Nat.fib (j + s) : ZMod m) := by
  unfold Bgen
  apply Finset.sum_subset (Finset.range_mono hN)
  intro j hj hjN
  rw [Finset.mem_range] at hj hjN
  rw [digit_eq_zero hm (by omega : k + 2 ≤ j)]
  simp

lemma digit_succ (k j : ℕ) : digit m k (j + 1) = digit m (k / m) j := by
  unfold digit
  rw [pow_succ', ← Nat.div_div_eq_div_mul]

lemma digit_zero (k : ℕ) : digit m k 0 = k % m := by
  unfold digit; simp

/-- Peel off the lowest digit: `Bgen s m k = (k % m)·F_s + Bgen (s+1) m (k / m)`. -/
lemma Bgen_peel (hm : 2 ≤ m) (s k : ℕ) :
    Bgen s m k = (k % m : ZMod m) * (Nat.fib s : ZMod m) + Bgen (s + 1) m (k / m) := by
  rw [Bgen_eq_sum hm s k (k + 3) (by omega), Finset.sum_range_succ']
  have hshift : (∑ j ∈ Finset.range (k + 2),
        (digit m k (j + 1) : ZMod m) * (Nat.fib (j + 1 + s) : ZMod m))
      = Bgen (s + 1) m (k / m) := by
    rw [Bgen_eq_sum hm (s + 1) (k / m) (k + 2) (by
      have : k / m ≤ k := Nat.div_le_self k m; omega)]
    apply Finset.sum_congr rfl
    intro j _
    rw [digit_succ, show j + 1 + s = j + (s + 1) by omega]
  rw [hshift, digit_zero, zero_add, add_comm]

lemma Bgen_zero (s : ℕ) : Bgen s m 0 = 0 := by
  unfold Bgen digit
  simp

/-- Increment formula: if `t` is the number of trailing digits `m − 1`
of `k`, then `Bgen s m (k+1) − Bgen s m k = F_{t+s+2} − F_{s+1}`.
For `s = 0` this is `B(k+1) − B(k) = F_{t+2} − 1`. -/
lemma exists_trailing_diff (hm : 2 ≤ m) :
    ∀ k s : ℕ, ∃ t : ℕ, (∀ j < t, digit m k j = m - 1) ∧ digit m k t ≠ m - 1 ∧
      Bgen s m (k + 1) - Bgen s m k
        = (Nat.fib (t + s + 2) : ZMod m) - (Nat.fib (s + 1) : ZMod m) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s
    by_cases h : k % m < m - 1
    · -- No trailing (m−1) digit: t = 0.
      refine ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j), ?_, ?_⟩
      · rw [digit_zero]; omega
      · have hk : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
        have hmod : (k + 1) % m = k % m + 1 := by
          conv_lhs => rw [hk]
          rw [show m * (k / m) + k % m + 1 = (k % m + 1) + m * (k / m) by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hdiv : (k + 1) / m = k / m := by
          conv_lhs => rw [hk]
          rw [show m * (k / m) + k % m + 1 = (k % m + 1) + m * (k / m) by ring,
            Nat.add_mul_div_left _ _ (by omega : 0 < m),
            Nat.div_eq_of_lt (by omega : k % m + 1 < m), Nat.zero_add]
        rw [Bgen_peel hm s (k + 1), Bgen_peel hm s k, hmod, hdiv]
        have hfib : (Nat.fib (0 + s + 2) : ZMod m) - (Nat.fib (s + 1) : ZMod m)
            = (Nat.fib s : ZMod m) := by
          have := congrArg (fun n : ℕ => (n : ZMod m)) (Nat.fib_add_two (n := s))
          push_cast at this
          rw [show 0 + s + 2 = s + 2 by omega]
          linear_combination this
        rw [hfib]
        push_cast
        ring
    · -- Lowest digit is m − 1: recurse on k / m with shift s + 1.
      have hmodk : k % m = m - 1 := by
        have := digit_lt hm k 0
        rw [digit_zero] at this
        omega
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hmodk; omega
        · exact hpos
      obtain ⟨t', ht'lt, ht'ne, ht'diff⟩ :=
        ih (k / m) (Nat.div_lt_self hkpos (by omega : 1 < m)) (s + 1)
      refine ⟨t' + 1, ?_, ?_, ?_⟩
      · intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · rw [digit_zero]; exact hmodk
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          rw [digit_succ]
          exact ht'lt i (by omega)
      · rw [digit_succ]; exact ht'ne
      · have hk : k = m * (k / m) + (m - 1) := by
          conv_lhs => rw [← Nat.div_add_mod k m]
          rw [hmodk]
        have hmod : (k + 1) % m = 0 := by
          conv_lhs => rw [hk]
          rw [show m * (k / m) + (m - 1) + 1 = m * (k / m + 1) by
            rw [Nat.mul_add, Nat.mul_one]; omega]
          exact Nat.mul_mod_right m _
        have hdiv : (k + 1) / m = k / m + 1 := by
          conv_lhs => rw [hk]
          rw [show m * (k / m) + (m - 1) + 1 = m * (k / m + 1) by
            rw [Nat.mul_add, Nat.mul_one]; omega]
          exact Nat.mul_div_cancel_left _ (by omega : 0 < m)
        rw [Bgen_peel hm s (k + 1), Bgen_peel hm s k, hmod, hdiv, hmodk]
        have hcast : ((m - 1 : ℕ) : ZMod m) = -1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), ZMod.natCast_self, Nat.cast_one]
          simp
        have hfib : (Nat.fib (t' + 1 + s + 2) : ZMod m) - (Nat.fib (s + 1) : ZMod m)
            = ((Nat.fib (t' + (s + 1) + 2) : ZMod m) - (Nat.fib (s + 1 + 1) : ZMod m))
              + (Nat.fib s : ZMod m) := by
          have h1 := congrArg (fun n : ℕ => (n : ZMod m)) (Nat.fib_add_two (n := s))
          push_cast at h1
          rw [show t' + 1 + s + 2 = t' + (s + 1) + 2 by omega,
            show s + 1 + 1 = s + 2 by omega]
          linear_combination h1
        rw [hfib, ← ht'diff, hcast]
        push_cast
        ring

/-- Every trailing length `t` is realized, by `k = m^t − 1`:
`Bgen s m (m^t) − Bgen s m (m^t − 1) = F_{t+s+2} − F_{s+1}`. -/
lemma diff_pow_sub_one (hm : 2 ≤ m) :
    ∀ t s : ℕ, Bgen s m (m ^ t) - Bgen s m (m ^ t - 1)
      = (Nat.fib (t + s + 2) : ZMod m) - (Nat.fib (s + 1) : ZMod m) := by
  intro t
  induction t with
  | zero =>
    intro s
    simp only [pow_zero, Nat.reduceSub, Bgen_zero, sub_zero]
    rw [Bgen_peel hm s 1]
    have h1 : (1 : ℕ) % m = 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (1 : ℕ) / m = 0 := Nat.div_eq_of_lt (by omega)
    rw [h1, h2, Bgen_zero, add_zero]
    have hfib := congrArg (fun n : ℕ => (n : ZMod m)) (Nat.fib_add_two (n := s))
    push_cast at hfib
    rw [show 0 + s + 2 = s + 2 by omega]
    linear_combination -hfib
  | succ t ih =>
    intro s
    have hpow : m ^ (t + 1) = m * m ^ t := pow_succ' m t
    have hge : 1 ≤ m ^ t := Nat.one_le_pow t m (by omega)
    have hsub : m ^ (t + 1) - 1 = (m - 1) + m * (m ^ t - 1) := by
      rw [hpow]
      obtain ⟨n, hn⟩ : ∃ n, m ^ t = n + 1 := ⟨m ^ t - 1, by omega⟩
      rw [hn, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
      omega
    have hmod1 : (m ^ (t + 1)) % m = 0 := by
      rw [hpow]; exact Nat.mul_mod_right m _
    have hdiv1 : (m ^ (t + 1)) / m = m ^ t := by
      rw [hpow]; exact Nat.mul_div_cancel_left _ (by omega : 0 < m)
    have hmod2 : (m ^ (t + 1) - 1) % m = m - 1 := by
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv2 : (m ^ (t + 1) - 1) / m = m ^ t - 1 := by
      rw [hsub, Nat.add_mul_div_left _ _ (by omega : 0 < m),
        Nat.div_eq_of_lt (by omega : m - 1 < m), Nat.zero_add]
    rw [Bgen_peel hm s (m ^ (t + 1)), Bgen_peel hm s (m ^ (t + 1) - 1),
      hmod1, hdiv1, hmod2, hdiv2]
    have hcast : ((m - 1 : ℕ) : ZMod m) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), ZMod.natCast_self, Nat.cast_one]
      simp
    have hfib : (Nat.fib (t + 1 + s + 2) : ZMod m) - (Nat.fib (s + 1) : ZMod m)
        = ((Nat.fib (t + (s + 1) + 2) : ZMod m) - (Nat.fib (s + 1 + 1) : ZMod m))
          + (Nat.fib s : ZMod m) := by
      have h1 := congrArg (fun n : ℕ => (n : ZMod m)) (Nat.fib_add_two (n := s))
      push_cast at h1
      rw [show t + 1 + s + 2 = t + (s + 1) + 2 by omega,
        show s + 1 + 1 = s + 2 by omega]
      linear_combination h1
    rw [hfib, ← ih (s + 1), hcast]
    push_cast
    ring

/-- Pure periodicity: some `p ≥ 2` has `F_p ≡ 0 (mod m)`. -/
lemma exists_fib_eq_zero (hm : 2 ≤ m) :
    ∃ p : ℕ, 2 ≤ p ∧ (Nat.fib p : ZMod m) = 0 := by
  -- The pairs (Fⱼ, F_{j+1}) in the finite space (ZMod m)² repeat.
  haveI : NeZero m := ⟨by omega⟩
  haveI : Fintype (ZMod m) := ZMod.fintype m
  haveI : Finite (ZMod m × ZMod m) := Finite.of_fintype _
  obtain ⟨a, b, hab, hpair⟩ :=
    Finite.exists_ne_map_eq_of_infinite
      (fun j : ℕ => ((Nat.fib j : ZMod m), (Nat.fib (j + 1) : ZMod m)))
  wlog hlt : a < b generalizing a b with H
  · exact H b a (Ne.symm hab) hpair.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hab))
  -- Run the recurrence backwards from (a, b) down to (0, b − a).
  have hback : ∀ i ≤ a,
      (Nat.fib (a - i) : ZMod m) = (Nat.fib (b - i) : ZMod m) ∧
      (Nat.fib (a - i + 1) : ZMod m) = (Nat.fib (b - i + 1) : ZMod m) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      constructor
      · -- F_{a−i−1} = F_{a−i+1} − F_{a−i}, similarly for b.
        have ea : a - (i + 1) + 2 = a - i + 1 := by omega
        have eb : b - (i + 1) + 2 = b - i + 1 := by omega
        have fa := congrArg (fun n : ℕ => (n : ZMod m))
          (Nat.fib_add_two (n := a - (i + 1)))
        have fb := congrArg (fun n : ℕ => (n : ZMod m))
          (Nat.fib_add_two (n := b - (i + 1)))
        push_cast at fa fb
        rw [ea] at fa
        rw [eb] at fb
        have e1 : a - (i + 1) + 1 = a - i := by omega
        have e2 : b - (i + 1) + 1 = b - i := by omega
        rw [e1] at fa
        rw [e2] at fb
        linear_combination -fa + fb + h2 - h1
      · have e1 : a - (i + 1) + 1 = a - i := by omega
        have e2 : b - (i + 1) + 1 = b - i := by omega
        rw [e1, e2]
        exact h1
  obtain ⟨hp0, -⟩ := hback a le_rfl
  rw [Nat.sub_self] at hp0
  simp only [Nat.fib_zero, Nat.cast_zero] at hp0
  refine ⟨b - a, ?_, hp0.symm⟩
  rcases Nat.lt_or_ge (b - a) 2 with h | h
  · -- b − a = 1, but F₁ = 1 ≢ 0 in ZMod m since m ≥ 2.
    have h' : b - a = 1 := by omega
    rw [h'] at hp0
    rw [Nat.fib_one, Nat.cast_one] at hp0
    have h10 : (1 : ZMod m) ≠ 0 := by
      haveI : Fact (1 < m) := ⟨hm⟩
      exact one_ne_zero
    exact absurd hp0.symm h10
  · exact h

/-- Shifting the index by 2 does not change the residue image:
`{F_{t+2} mod m : t ≥ 0} = R_m`. -/
lemma range_fib_add_two (hm : 2 ≤ m) :
    Set.range (fun t => (Nat.fib (t + 2) : ZMod m)) = R m := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨t + 2, rfl⟩
  · rintro _ ⟨j, rfl⟩
    rcases Nat.lt_or_ge j 2 with hj | hj
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · obtain ⟨p, hp2, hp0⟩ := exists_fib_eq_zero hm
        exact ⟨p - 2, by show (Nat.fib (p - 2 + 2) : ZMod m) = (Nat.fib 0 : ZMod m); rw [show p - 2 + 2 = p by omega]; simp [hp0]⟩
      · exact ⟨0, by simp [Nat.fib_one, Nat.fib_two]⟩
    · exact ⟨j - 2, by show (Nat.fib (j - 2 + 2) : ZMod m) = (Nat.fib j : ZMod m); rw [show j - 2 + 2 = j by omega]⟩

/-- `B(1) = F₀ = 0`. -/
lemma B_one (hm : 2 ≤ m) : B m 1 = 0 := by
  unfold B
  rw [Bgen_peel hm 0 1]
  have h1 : (1 : ℕ) % m = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : (1 : ℕ) / m = 0 := Nat.div_eq_of_lt (by omega)
  rw [h1, h2, Bgen_zero]
  simp

/-- **Offset-1 formula** (§1, equation (1) at `q = 1`):
`Δ_m(1) = B(1) − F₂ + R_m`. -/
theorem delta_one (hm : 2 ≤ m) :
    Δ m 1 = {x : ZMod m | ∃ r ∈ R m, x = B m 1 - (Nat.fib 2 : ZMod m) + r} := by
  have hB1 : B m 1 - (Nat.fib 2 : ZMod m) = -1 := by
    rw [B_one hm]
    simp [Nat.fib_two]
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨t, -, -, hdiff⟩ := exists_trailing_diff hm k 0
    refine ⟨(Nat.fib (t + 2) : ZMod m), ⟨t + 2, rfl⟩, ?_⟩
    rw [hB1]
    show B m (k + 1) - B m k = -1 + (Nat.fib (t + 2) : ZMod m)
    unfold B
    rw [hdiff]
    simp [Nat.fib_one]
    ring
  · rintro ⟨r, hr, rfl⟩
    rw [hB1]
    have hr' : r ∈ Set.range (fun t => (Nat.fib (t + 2) : ZMod m)) := by
      rw [range_fib_add_two hm]; exact hr
    obtain ⟨t, rfl⟩ := hr'
    refine ⟨m ^ t - 1, ?_⟩
    have hge : 1 ≤ m ^ t := Nat.one_le_pow t m (by omega)
    show B m (m ^ t - 1 + 1) - B m (m ^ t - 1) = -1 + (Nat.fib (t + 2) : ZMod m)
    rw [show m ^ t - 1 + 1 = m ^ t by omega]
    show B m (m ^ t) - B m (m ^ t - 1) = -1 + (Nat.fib (t + 2) : ZMod m)
    unfold B
    rw [diff_pow_sub_one hm t 0]
    simp [Nat.fib_one]
    ring

/-- **Full coverage at offset 1** (§1, statements 2 ⟺ 3):
`Δ_m(1) = ℤ/mℤ` if and only if `R_m = ℤ/mℤ`. -/
theorem delta_one_eq_univ_iff (hm : 2 ≤ m) :
    Δ m 1 = Set.univ ↔ R m = Set.univ := by
  rw [delta_one hm]
  have hB1 : B m 1 - (Nat.fib 2 : ZMod m) = -1 := by
    rw [B_one hm]
    simp [Nat.fib_two]
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro r
    have : r - 1 ∈ {x : ZMod m | ∃ r' ∈ R m, x = B m 1 - (Nat.fib 2 : ZMod m) + r'} := by
      rw [h]; exact Set.mem_univ _
    obtain ⟨r', hr', heq⟩ := this
    rw [hB1] at heq
    have : r = r' := by linear_combination heq
    rw [this]; exact hr'
  · intro h
    apply Set.eq_univ_of_forall
    intro x
    exact ⟨x + 1, by rw [h]; exact Set.mem_univ _, by rw [hB1]; ring⟩

end DingDefective
