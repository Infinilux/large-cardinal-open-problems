/-
Formalization of the key-class counting step in
`adjacent-math/ilto-dichromatic-growth/paper/GeneralSequenceGrowth.md`
(upper-bound paragraph of the proof).

Scope: only the two facts about the key
  κ(p, q, e) = (p + q, (p + q) · p, e),   p, q ∈ 𝔽₂ᵏ, e ∈ 𝔽₂ʳ,
used there:
  * the image of κ has at most `2^r * (2^(k+1) - 1)` elements
    (the `d = 0` class has only `h = 0`);
  * inside one fiber of κ, the dot product of the concatenated
    vectors `(p, q, e) · (P, Q, E)` is constant, depending only
    on the key (in fact it equals `d · d + e · e`).
The ILTO graph construction, the dicoloring argument and the lower
bound are formalized in the companion modules `IltoDefs`, `IltoUpper`,
`IltoLower`, `IltoStep` and `IltoMain`.  All arithmetic is over `ZMod 2`.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

namespace IltoKey

/-- Vectors over `𝔽₂` of length `k`. -/
abbrev Vec (k : ℕ) := Fin k → ZMod 2

/-- The standard dot product over `𝔽₂`. -/
def dot {k : ℕ} (u v : Vec k) : ZMod 2 := ∑ i, u i * v i

/-- The key `κ(p, q, e) = (p + q, (p + q) · p, e)`. -/
def key (k r : ℕ) (x : Vec k × Vec k × Vec r) : Vec k × ZMod 2 × Vec r :=
  (x.1 + x.2.1, dot (x.1 + x.2.1) x.1, x.2.2)

/-- Dot product of the concatenated vectors `(p, q, e)` and `(P, Q, E)`. -/
def concatDot {k r : ℕ} (x y : Vec k × Vec k × Vec r) : ZMod 2 :=
  dot x.1 y.1 + dot x.2.1 y.2.1 + dot x.2.2 y.2.2

theorem dot_add_left {k : ℕ} (u v w : Vec k) :
    dot (u + v) w = dot u w + dot v w := by
  simp [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_add_right {k : ℕ} (u v w : Vec k) :
    dot u (v + w) = dot u v + dot u w := by
  simp [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_comm {k : ℕ} (u v : Vec k) : dot u v = dot v u := by
  simp [dot, mul_comm]

theorem dot_zero_left {k : ℕ} (v : Vec k) : dot 0 v = 0 := by
  simp [dot]

/-- Inside one fiber of `κ`, the concatenated dot product depends only
on the key: if `κ x = κ y = (d, h, e)` then `x · y = d · d + e · e`
(the paper's `h + h + d · d + e · e`, with `h + h = 0` over `𝔽₂`). -/
theorem concatDot_eq_of_key_eq {k r : ℕ} {x y : Vec k × Vec k × Vec r}
    (hxy : key k r x = key k r y) :
    concatDot x y = dot (key k r x).1 (key k r x).1
      + dot (key k r x).2.2 (key k r x).2.2 := by
  obtain ⟨p, q, e⟩ := x
  obtain ⟨P, Q, E⟩ := y
  simp only [key, Prod.mk.injEq] at hxy
  obtain ⟨hd, hh, he⟩ := hxy
  -- `q = p + d` and `Q = P + d` where `d = p + q = P + Q`, in char 2.
  have hq : q = p + (p + q) := by
    funext i
    simp only [Pi.add_apply]
    rw [show p i + (p i + q i) = (p i + p i) + q i from by ac_rfl,
      CharTwo.add_self_eq_zero, zero_add]
  have hQ : Q = P + (p + q) := by
    have : Q = P + (P + Q) := by
      funext i
      simp only [Pi.add_apply]
      rw [show P i + (P i + Q i) = (P i + P i) + Q i from by ac_rfl,
        CharTwo.add_self_eq_zero, zero_add]
    rwa [← hd] at this
  have hexpand : dot q Q
      = (dot p P + dot p (p + q)) + (dot (p + q) P + dot (p + q) (p + q)) := by
    conv_lhs => rw [hq, hQ]
    rw [dot_add_left p (p + q) (P + (p + q)), dot_add_right p P (p + q),
      dot_add_right (p + q) P (p + q)]
  -- `dot p P` occurs twice and `dot (p+q) p = dot (p+q) P` by `hh`.
  have hcomm : dot p (p + q) = dot (p + q) p := dot_comm _ _
  have hcomm' : dot (p + q) P = dot (p + q) p := by
    have h := hh.symm
    rwa [← hd] at h
  simp only [concatDot, key]
  rw [← he, hexpand, hcomm, hcomm']
  have hcancel : dot p P
      + ((dot p P + dot (p + q) p) + (dot (p + q) p + dot (p + q) (p + q)))
      = dot (p + q) (p + q) := by
    rw [show dot p P
        + ((dot p P + dot (p + q) p) + (dot (p + q) p + dot (p + q) (p + q)))
        = (dot p P + dot p P)
          + (dot (p + q) p + dot (p + q) p) + dot (p + q) (p + q) from by ac_rfl,
      CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add, zero_add]
  rw [hcancel]

/-- Corollary: the concatenated dot product is constant on a fiber. -/
theorem concatDot_const_on_fiber {k r : ℕ}
    {x y x' y' : Vec k × Vec k × Vec r}
    (hxy : key k r x = key k r y) (hx'y' : key k r x' = key k r y')
    (hxx' : key k r x = key k r x') :
    concatDot x y = concatDot x' y' := by
  rw [concatDot_eq_of_key_eq hxy, concatDot_eq_of_key_eq hx'y', hxx']

/-- The image of `κ` has at most `2^r * (2^(k+1) - 1)` elements:
every value `(d, h, e)` with `d = 0` has `h = 0`. -/
theorem card_image_key_le (k r : ℕ) :
    (Finset.univ.image (key k r)).card ≤ 2 ^ r * (2 ^ (k + 1) - 1) := by
  classical
  set allowed : Finset (Vec k × ZMod 2 × Vec r) :=
    Finset.univ.filter (fun t => t.1 ≠ 0 ∨ t.2.1 = 0) with hallowed
  have hsub : Finset.univ.image (key k r) ⊆ allowed := by
    intro t ht
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ht
    obtain ⟨⟨p, q, e⟩, rfl⟩ := ht
    simp only [hallowed, Finset.mem_filter, Finset.mem_univ, true_and, key]
    by_cases hd : p + q = 0
    · right
      rw [hd]
      exact dot_zero_left p
    · left
      exact hd
  refine le_trans (Finset.card_le_card hsub) ?_
  -- Count `allowed` by removing the excluded values `(0, 1, e)`.
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Vec k × ZMod 2 × Vec r)))
    (fun t : Vec k × ZMod 2 × Vec r => t.1 ≠ 0 ∨ t.2.1 = 0)
  have hnot : (Finset.univ.filter
      (fun t : Vec k × ZMod 2 × Vec r => ¬ (t.1 ≠ 0 ∨ t.2.1 = 0))).card
      = 2 ^ r := by
    have heq : Finset.univ.filter
        (fun t : Vec k × ZMod 2 × Vec r => ¬ (t.1 ≠ 0 ∨ t.2.1 = 0))
        = Finset.univ.image (fun e : Vec r => ((0 : Vec k), (1 : ZMod 2), e)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        not_or, not_not]
      constructor
      · rintro ⟨hd, hh⟩
        have h1 : t.2.1 = 1 := by
          have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
          rcases h01 t.2.1 with h | h
          · exact absurd h hh
          · exact h
        exact ⟨t.2.2, by
          obtain ⟨a, b, c⟩ := t
          simp only [Prod.mk.injEq]
          exact ⟨hd.symm, h1.symm, trivial⟩⟩
      · rintro ⟨e, rfl⟩
        exact ⟨rfl, one_ne_zero⟩
    rw [heq, Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    · intro a b hab
      simpa using congrArg Prod.snd (congrArg Prod.snd hab)
  have huniv : (Finset.univ : Finset (Vec k × ZMod 2 × Vec r)).card
      = 2 ^ k * 2 * 2 ^ r := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_fin]
    ac_rfl
  rw [hnot, huniv] at hsplit
  have hmul : 2 ^ r * (2 ^ (k + 1) - 1) = 2 ^ r * 2 ^ (k + 1) - 2 ^ r := by
    rw [Nat.mul_sub, Nat.mul_one]
  have hpow : 2 ^ r * 2 ^ (k + 1) = 2 ^ k * 2 * 2 ^ r := by
    rw [pow_succ]
    ac_rfl
  rw [hallowed]
  omega

end IltoKey
