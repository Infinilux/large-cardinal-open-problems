import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Counting admissible pairs on a circle over `F_p`

Formalization of the "Counting the admissible pairs" section of
`adjacent-math/taeuber-arp/paper/ConvexPolyiamondShapeCount.md`
in Infinilux/xiaoti-kuangzuo.

For an odd prime `p` and nonzero `c ∈ F_p`, with `χ` the quadratic
character of `F_p` (extended by zero at zero):

* the number of pairs `(x, y) ∈ F_p²` with `x² + y² = c` is
  `p - χ(-1) ≥ p - 1`;
* exactly half of these solutions satisfy any prescribed parity
  condition on the sum `a + d` of the representatives
  `a, d ∈ {0, …, p-1}` of the coordinates, so at least `(p-1)/2`
  solutions meet the parity condition (in the paper,
  `a + d ≡ k (mod 2)`).

The proof follows the paper: the count is
`p + Σₓ χ(c - x²)`, and `Σₓ χ(x² - c) = -1` because
`y² = x² - c` has exactly `p - 1` solutions via the invertible
substitution `(x, y) ↦ (x - y, x + y)`, whose image consists of the
pairs with product `c`.  The parity statement uses the paper's
fixed-point-free involution negating the first nonzero coordinate,
which sends a representative `j ∈ {1, …, p-1}` to `p - j` and hence
reverses the parity of `a + d` since `p` is odd.

Not formalized: the polyiamond parametrization, the congruence
quotient, and the prime-number-theorem asymptotic bound.

No `sorry`, no custom axioms.
-/

namespace TaeuberArp

open Finset

variable {p : ℕ} [Fact p.Prime]

private theorem two_ne_zero (hpodd : Odd p) : (2 : ZMod p) ≠ 0 := by
  have hp := Fact.out (p := p.Prime)
  intro h
  have hdvd : p ∣ 2 := by
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    exact (ZMod.natCast_eq_zero_iff 2 p).mp h'
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ p := hp.two_le
  have : p = 2 := by omega
  subst this
  exact absurd hpodd (by decide)

/-- The number of square roots of `a ∈ F_p` is `1 + χ(a)`. -/
private theorem card_sqrt (hpodd : Odd p) (a : ZMod p) :
    ((univ.filter fun y : ZMod p => y ^ 2 = a).card : ℤ)
      = 1 + quadraticChar (ZMod p) a := by
  by_cases ha : a = 0
  · subst ha
    have : univ.filter (fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y
      simp
    rw [this]
    simp
  · by_cases hs : IsSquare a
    · have hs' := hs
      obtain ⟨r, hr⟩ := hs
      have hr0 : r ≠ 0 := by
        rintro rfl
        simp at hr
        exact ha hr
      have hne : r ≠ -r := by
        intro h
        have h2r : (2 : ZMod p) * r = 0 := by linear_combination h
        rcases mul_eq_zero.mp h2r with h' | h'
        · exact two_ne_zero hpodd h'
        · exact hr0 h'
      have hfilter : univ.filter (fun y : ZMod p => y ^ 2 = a) = {r, -r} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · intro hy
          have : y ^ 2 = r ^ 2 := by rw [hy, hr]; ring
          exact sq_eq_sq_iff_eq_or_eq_neg.mp this
        · rintro (rfl | rfl)
          · rw [hr]; ring
          · rw [hr]; ring
      rw [hfilter, card_pair hne]
      have hχ : quadraticChar (ZMod p) a = 1 :=
        (quadraticChar_one_iff_isSquare ha).mpr hs'
      rw [hχ]
      norm_num
    · have hfilter : univ.filter (fun y : ZMod p => y ^ 2 = a) = ∅ := by
        ext y
        simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy
        exact hs ⟨y, by rw [← hy]; ring⟩
      rw [hfilter]
      have hχ : quadraticChar (ZMod p) a = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hs
      rw [hχ]
      simp

/-- Count pairs by summing over the first coordinate. -/
private theorem card_pairs (P : ZMod p → ZMod p → Prop)
    [DecidablePred (fun z : ZMod p × ZMod p => P z.1 z.2)]
    [∀ x, DecidablePred (P x)] :
    ((univ.filter fun z : ZMod p × ZMod p => P z.1 z.2).card : ℤ)
      = ∑ x : ZMod p, ((univ.filter fun y : ZMod p => P x y).card : ℤ) := by
  calc ((univ.filter fun z : ZMod p × ZMod p => P z.1 z.2).card : ℤ)
      = ∑ z : ZMod p × ZMod p, (if P z.1 z.2 then (1 : ℤ) else 0) := by
        rw [card_filter]
        push_cast
        rfl
    _ = ∑ x : ZMod p, ∑ y : ZMod p, (if P x y then (1 : ℤ) else 0) :=
        Fintype.sum_prod_type _
    _ = ∑ x : ZMod p, ((univ.filter fun y : ZMod p => P x y).card : ℤ) := by
        apply sum_congr rfl
        intro x _
        rw [card_filter]
        push_cast
        rfl

/-- The hyperbola `y² = x² - c` (for `c ≠ 0`) has exactly `p - 1`
solutions: `(x, y) ↦ (x - y, x + y)` is a bijection onto the pairs
with product `c`. -/
private theorem card_hyperbola (hpodd : Odd p) {c : ZMod p} (hc : c ≠ 0) :
    (univ.filter fun z : ZMod p × ZMod p => z.2 ^ 2 = z.1 ^ 2 - c).card
      = p - 1 := by
  have h2 := two_ne_zero hpodd
  have hbij : (univ.filter fun z : ZMod p × ZMod p => z.2 ^ 2 = z.1 ^ 2 - c).card
      = (univ.filter fun z : ZMod p × ZMod p => z.1 * z.2 = c).card := by
    refine card_bij' (fun z _ => (z.1 - z.2, z.1 + z.2))
      (fun z _ => ((z.1 + z.2) / 2, (z.2 - z.1) / 2)) ?hi ?hj ?left ?right
    case hi =>
      rintro ⟨x, y⟩ hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      have : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
      rw [this, hz]
      simp
    case hj =>
      rintro ⟨u, v⟩ hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      field_simp
      linear_combination -4 * hz
    case left =>
      rintro ⟨x, y⟩ _
      simp only [Prod.mk.injEq]
      constructor <;> field_simp <;> ring
    case right =>
      rintro ⟨u, v⟩ _
      simp only [Prod.mk.injEq]
      constructor <;> field_simp <;> ring
  rw [hbij]
  have hcount : ∀ u : ZMod p,
      ((univ.filter fun v : ZMod p => u * v = c).card : ℤ)
        = if u = 0 then 0 else 1 := by
    intro u
    by_cases hu : u = 0
    · subst hu
      simp [Ne.symm hc]
    · have : univ.filter (fun v : ZMod p => u * v = c) = {c / u} := by
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h
          field_simp
          rw [← h]
          field_simp
        · intro h
          rw [h]
          field_simp
      rw [this]
      simp [hu]
  have hsum := card_pairs (p := p) (fun u v => u * v = c)
  rw [sum_congr rfl (fun u _ => hcount u)] at hsum
  have hsum2 : (∑ u : ZMod p, if u = 0 then (0 : ℤ) else 1) = p - 1 := by
    have h1 : (∑ u : ZMod p, if u = 0 then (0 : ℤ) else 1)
        = ∑ _u ∈ univ.erase (0 : ZMod p), (1 : ℤ) := by
      rw [← sum_subset (subset_univ (univ.erase (0 : ZMod p)))
        (fun u _ hu => by
          simp only [mem_erase, mem_univ, and_true, not_not] at hu
          rw [if_pos hu])]
      apply sum_congr rfl
      intro u hu
      simp only [mem_erase, mem_univ, and_true] at hu
      rw [if_neg hu]
    rw [h1, sum_const, card_erase_of_mem (mem_univ 0), card_univ, ZMod.card p]
    simp
    have hp1 : 1 ≤ p := (Fact.out (p := p.Prime)).one_lt.le
    omega
  rw [hsum2] at hsum
  have hp1 : 1 ≤ p := (Fact.out (p := p.Prime)).one_lt.le
  omega

/-- **Circle count**: for odd prime `p` and nonzero `c ∈ F_p`, the
number of pairs `(x, y)` with `x² + y² = c` is `p - χ(-1)`, hence
at least `p - 1`. -/
theorem card_circle (hpodd : Odd p) {c : ZMod p} (hc : c ≠ 0) :
    ((univ.filter fun z : ZMod p × ZMod p => z.1 ^ 2 + z.2 ^ 2 = c).card : ℤ)
        = p - quadraticChar (ZMod p) (-1)
      ∧ p - 1 ≤ (univ.filter fun z : ZMod p × ZMod p =>
          z.1 ^ 2 + z.2 ^ 2 = c).card := by
  -- Count by first coordinate: `p + Σₓ χ(c - x²)`.
  have hS : ((univ.filter fun z : ZMod p × ZMod p =>
        z.1 ^ 2 + z.2 ^ 2 = c).card : ℤ)
      = p + ∑ x : ZMod p, quadraticChar (ZMod p) (c - x ^ 2) := by
    rw [card_pairs (p := p) (fun x y => x ^ 2 + y ^ 2 = c)]
    have hterm : ∀ x : ZMod p,
        ((univ.filter fun y : ZMod p => x ^ 2 + y ^ 2 = c).card : ℤ)
          = 1 + quadraticChar (ZMod p) (c - x ^ 2) := by
      intro x
      have hfilter : univ.filter (fun y : ZMod p => x ^ 2 + y ^ 2 = c)
          = univ.filter (fun y : ZMod p => y ^ 2 = c - x ^ 2) := by
        apply filter_congr
        intro y _
        constructor <;> intro h <;> linear_combination h
      rw [hfilter]
      exact card_sqrt hpodd _
    rw [sum_congr rfl (fun x _ => hterm x), sum_add_distrib]
    simp [ZMod.card p]
  -- The hyperbola count gives `Σₓ χ(x² - c) = -1`.
  have hT : ((univ.filter fun z : ZMod p × ZMod p =>
        z.2 ^ 2 = z.1 ^ 2 - c).card : ℤ)
      = p + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 2 - c) := by
    refine Eq.trans (card_pairs (p := p) (fun x y => y ^ 2 = x ^ 2 - c)) ?_
    have hterm : ∀ x : ZMod p,
        ((univ.filter fun y : ZMod p => y ^ 2 = x ^ 2 - c).card : ℤ)
          = 1 + quadraticChar (ZMod p) (x ^ 2 - c) := fun x => card_sqrt hpodd _
    rw [sum_congr rfl (fun x _ => hterm x), sum_add_distrib]
    simp [ZMod.card p]
  have hp1 : 1 ≤ p := (Fact.out (p := p.Prime)).one_lt.le
  have hcardT : ((univ.filter fun z : ZMod p × ZMod p =>
        z.2 ^ 2 = z.1 ^ 2 - c).card : ℤ) = p - 1 := by
    have h := card_hyperbola hpodd hc
    omega
  have hsumχ : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 2 - c) = -1 := by
    linarith
  -- `χ(c - x²) = χ(-1) χ(x² - c)`.
  have hχ : ∑ x : ZMod p, quadraticChar (ZMod p) (c - x ^ 2)
      = -quadraticChar (ZMod p) (-1) := by
    have hterm : ∀ x : ZMod p, quadraticChar (ZMod p) (c - x ^ 2)
        = quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (x ^ 2 - c) := by
      intro x
      have : c - x ^ 2 = (-1) * (x ^ 2 - c) := by ring
      rw [this, map_mul]
    rw [sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum, hsumχ]
    ring
  rw [hχ] at hS
  refine ⟨by linarith, ?_⟩
  have hχ1 : quadraticChar (ZMod p) (-1) = 1
      ∨ quadraticChar (ZMod p) (-1) = -1 :=
    quadraticChar_dichotomy (neg_ne_zero.mpr one_ne_zero)
  rcases hχ1 with h | h <;> rw [h] at hS <;> omega

/-- The paper's involution: negate the first nonzero coordinate. -/
private def flip (z : ZMod p × ZMod p) : ZMod p × ZMod p :=
  if z.1 ≠ 0 then (-z.1, z.2) else (z.1, -z.2)

private theorem flip_flip (z : ZMod p × ZMod p) : flip (flip z) = z := by
  by_cases h : z.1 ≠ 0
  · have h' : (-z.1) ≠ 0 := neg_ne_zero.mpr h
    simp [flip, h, h']
  · simp [flip, h]

/-- **Parity half**: exactly half of the solutions of `x² + y² = c`
(`c ≠ 0`) satisfy any prescribed parity condition on the sum of the
representatives in `0, …, p-1`.  In particular at least `(p-1)/2`
solutions meet the condition, as in the paper. -/
theorem half_parity (hpodd : Odd p) {c : ZMod p} (hc : c ≠ 0) (k : ℕ) :
    2 * (univ.filter fun z : ZMod p × ZMod p =>
        z.1 ^ 2 + z.2 ^ 2 = c ∧ (z.1.val + z.2.val) % 2 = k % 2).card
      = (univ.filter fun z : ZMod p × ZMod p => z.1 ^ 2 + z.2 ^ 2 = c).card
    ∧ (p - 1) / 2 ≤ (univ.filter fun z : ZMod p × ZMod p =>
        z.1 ^ 2 + z.2 ^ 2 = c ∧ (z.1.val + z.2.val) % 2 = k % 2).card := by
  set S := univ.filter (fun z : ZMod p × ZMod p => z.1 ^ 2 + z.2 ^ 2 = c) with hS
  set A := univ.filter (fun z : ZMod p × ZMod p =>
    z.1 ^ 2 + z.2 ^ 2 = c ∧ (z.1.val + z.2.val) % 2 = k % 2) with hA
  set B := univ.filter (fun z : ZMod p × ZMod p =>
    z.1 ^ 2 + z.2 ^ 2 = c ∧ ¬(z.1.val + z.2.val) % 2 = k % 2) with hB
  have hp0 : 0 < p := (Fact.out (p := p.Prime)).pos
  -- `flip` preserves `S`.
  have hflipS : ∀ z ∈ S, flip z ∈ S := by
    intro z hz
    simp only [hS, mem_filter, mem_univ, true_and] at hz ⊢
    by_cases h : z.1 ≠ 0 <;> simp [flip, h] <;> linear_combination hz
  -- `flip` reverses the parity of the representative sum on `S`.
  have hflipParity : ∀ z ∈ S,
      ((flip z).1.val + (flip z).2.val) % 2 ≠ (z.1.val + z.2.val) % 2 := by
    intro z hz
    simp only [hS, mem_filter, mem_univ, true_and] at hz
    have hodd : p % 2 = 1 := Nat.odd_iff.mp hpodd
    by_cases h : z.1 ≠ 0
    · have hval : (-z.1).val = p - z.1.val := by
        haveI : NeZero z.1 := ⟨h⟩
        exact ZMod.val_neg_of_ne_zero z.1
      haveI : NeZero p := ⟨hp0.ne'⟩
      have hlt : z.1.val < p := ZMod.val_lt _
      have hpos : 0 < z.1.val := by
        rcases Nat.eq_zero_or_pos z.1.val with h0 | h0
        · exfalso
          apply h
          haveI : NeZero p := ⟨hp0.ne'⟩
          have hcast : ((z.1.val : ℕ) : ZMod p) = z.1 := ZMod.natCast_rightInverse z.1
          rw [h0] at hcast
          simpa using hcast.symm
        · exact h0
      simp only [flip, if_pos h]
      omega
    · have hz1 : z.1 = 0 := not_not.mp h
      have hz2 : z.2 ≠ 0 := by
        intro h2
        rw [hz1, h2] at hz
        simp at hz
        exact hc hz.symm
      have hval : (-z.2).val = p - z.2.val := by
        haveI : NeZero z.2 := ⟨hz2⟩
        exact ZMod.val_neg_of_ne_zero z.2
      haveI : NeZero p := ⟨hp0.ne'⟩
      have hlt : z.2.val < p := ZMod.val_lt _
      have hpos : 0 < z.2.val := by
        rcases Nat.eq_zero_or_pos z.2.val with h0 | h0
        · exfalso
          apply hz2
          haveI : NeZero p := ⟨hp0.ne'⟩
          have hcast : ((z.2.val : ℕ) : ZMod p) = z.2 := ZMod.natCast_rightInverse z.2
          rw [h0] at hcast
          simpa using hcast.symm
        · exact h0
      simp only [flip, if_neg h]
      omega
  -- Hence `flip` bijects `A` with `B`.
  have hAB : A.card = B.card := by
    refine card_bij' (fun z _ => flip z) (fun z _ => flip z) ?hi ?hj ?left ?right
    case hi =>
      intro z hz
      simp only [hA, mem_filter, mem_univ, true_and] at hz
      have hzS : z ∈ S := by rw [hS]; exact mem_filter.mpr ⟨mem_univ z, hz.1⟩
      have hflip := hflipS z hzS
      simp only [hS, mem_filter, mem_univ, true_and] at hflip
      simp only [hB, mem_filter, mem_univ, true_and]
      refine ⟨hflip, ?_⟩
      intro hpar
      exact hflipParity z hzS (by rw [hpar, hz.2])
    case hj =>
      intro z hz
      simp only [hB, mem_filter, mem_univ, true_and] at hz
      have hzS : z ∈ S := by rw [hS]; exact mem_filter.mpr ⟨mem_univ z, hz.1⟩
      have hflip := hflipS z hzS
      simp only [hS, mem_filter, mem_univ, true_and] at hflip
      simp only [hA, mem_filter, mem_univ, true_and]
      refine ⟨hflip, ?_⟩
      by_contra hpar
      exact hz.2 (by
        have hne := hflipParity z hzS
        omega)
    case left =>
      intro z _
      exact flip_flip z
    case right =>
      intro z _
      exact flip_flip z
  have hpartition : A.card + B.card = S.card := by
    have : A ∪ B = S := by
      ext z
      simp only [hA, hB, hS, mem_union, mem_filter, mem_univ, true_and]
      tauto
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro z hzA hzB
      simp only [hA, mem_filter, mem_univ, true_and] at hzA
      simp only [hB, mem_filter, mem_univ, true_and] at hzB
      exact hzB.2 hzA.2
    rw [← this, card_union_of_disjoint hdisj]
  have h2A : 2 * A.card = S.card := by omega
  refine ⟨h2A, ?_⟩
  have hge := (card_circle hpodd hc).2
  rw [← hS] at hge
  omega

end TaeuberArp
