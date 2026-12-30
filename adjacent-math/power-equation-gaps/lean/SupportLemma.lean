import Mathlib.Tactic

attribute [local instance] Classical.propDecidable

/-!
# Support lemma for twisted exponential sums

Formalization of the **Support lemma** in §1 of
`adjacent-math/power-equation-gaps/paper/DerivedLengthThree.md`
in Infinilux/xiaoti-kuangzuo.  The rest of that paper (the
metabelian gap, the derived-length-three family, `d_min(n) = 3`)
is not formalized here.

In the paper, `G` is a finite metabelian group, `A = G'` is written
additively, and `T_g(a) = g⁻¹ag` is conjugation.  The lemma states:

> Given finitely many distinct integer indices `J` and a nonzero
> function `F(g) = Σ_{j∈J} T_g^j a_j` with `a_j ∈ A`, its support
> proportion on finite `G` is at least `2^{-(|J|-1)}`.

## Abstraction

Rather than formalizing metabelian groups, `T` is abstracted to a
family `T : G → A → A`, where `G` is a finite group and `A` an
additive commutative group, satisfying exactly the properties of
the paper's conjugation action that the proof uses:

* `hadd`: each `T g` is additive
  (conjugation is a homomorphism on the abelian group `A = G'`);
* `hcomp`: `T (g * b) x = T b (T g x)`
  (in the paper, `(gb)⁻¹x(gb) = b⁻¹(g⁻¹xg)b`);
* `hcomm`: `T g (T b x) = T b (T g x)`
  (the paper: "These automorphisms commute", since the action
  factors through the abelian quotient `H = G/A`);
* `hbij`: each `T g` is bijective
  (conjugation is an automorphism of `A`).

No other property of the original setting is assumed; in
particular the conclusion is not built into the hypotheses.
`Tpow T hbij g j` is the `j`-th power (`j : ℤ`) of the
automorphism `T g`, so `F J a g = Σ j ∈ J, Tpow T hbij g j (a j)`
is the paper's `F(g) = Σ_{j∈J} T_g^j a_j`.

The main theorem is stated in integer form,
`|G| ≤ 2^{|J|-1} · |supp F|`, with the support-proportion form
`|supp F| / |G| ≥ 1 / 2^{|J|-1}` as a corollary.

No `sorry`, no custom axioms.
-/

namespace PowerEquationGaps

variable {G A : Type*} [Group G] [Fintype G] [AddCommGroup A]
  {T : G → A → A}

/-- The `j`-th power (`j : ℤ`) of the automorphism `T g`. -/
noncomputable def Tpow (hbij : ∀ g, Function.Bijective (T g))
    (g : G) (j : ℤ) (x : A) : A :=
  ((Equiv.ofBijective (T g) (hbij g)) ^ j) x

section TpowProperties

variable (hadd : ∀ g x y, T g (x + y) = T g x + T g y)
  (hcomp : ∀ g b x, T (g * b) x = T b (T g x))
  (hcomm : ∀ g b x, T g (T b x) = T b (T g x))
  (hbij : ∀ g, Function.Bijective (T g))

include hcomp hbij in
omit [Fintype G] [AddCommGroup A] in
private theorem perm_mul (g b : G) :
    Equiv.ofBijective (T (g * b)) (hbij (g * b))
      = Equiv.ofBijective (T b) (hbij b)
        * Equiv.ofBijective (T g) (hbij g) :=
  Equiv.ext fun x => hcomp g b x

include hcomm hbij in
omit [Group G] [Fintype G] [AddCommGroup A] in
private theorem perm_commute (g b : G) :
    Commute (Equiv.ofBijective (T g) (hbij g))
      (Equiv.ofBijective (T b) (hbij b)) :=
  Equiv.ext fun x => hcomm g b x

include hcomp hcomm hbij in
omit [Fintype G] [AddCommGroup A] in
/-- `(T_{gb})^j = T_b^j ∘ T_g^j`, from `T_{gb} = T_b ∘ T_g` and
commutativity. -/
theorem tpow_mul (g b : G) (j : ℤ) (x : A) :
    Tpow hbij (g * b) j x = Tpow hbij b j (Tpow hbij g j x) := by
  unfold Tpow
  rw [perm_mul hcomp hbij g b,
    (perm_commute hcomm hbij b g).mul_zpow]
  rfl

include hcomm hbij in
omit [Group G] [Fintype G] [AddCommGroup A] in
/-- Powers of the `T_g` commute with each other. -/
theorem tpow_commute (g b : G) (j k : ℤ) (x : A) :
    Tpow hbij g j (Tpow hbij b k x)
      = Tpow hbij b k (Tpow hbij g j x) := by
  unfold Tpow
  have h := (perm_commute hcomm hbij g b).zpow_zpow j k
  exact Equiv.ext_iff.mp h.eq x

include hadd hbij in
omit [Group G] [Fintype G] in
/-- Each `Tpow` is additive. -/
theorem tpow_add (g : G) (j : ℤ) (x y : A) :
    Tpow hbij g j (x + y) = Tpow hbij g j x + Tpow hbij g j y := by
  -- First the natural-number powers, by induction.
  have hnat : ∀ n : ℕ, ∀ x y : A,
      Tpow hbij g (n : ℤ) (x + y)
        = Tpow hbij g (n : ℤ) x + Tpow hbij g (n : ℤ) y := by
    intro n
    induction n with
    | zero =>
      intro x y
      simp [Tpow]
    | succ n ih =>
      intro x y
      have step : ∀ z : A, Tpow hbij g ((n + 1 : ℕ) : ℤ) z
          = Tpow hbij g (n : ℤ) (T g z) := by
        intro z
        unfold Tpow
        rw [Nat.cast_add, Nat.cast_one, zpow_add_one]
        rfl
      rw [step, step, step, hadd, ih]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · exact hnat n x y
  · -- Negative powers: the inverse of an additive bijection is
    -- additive, by injectivity.
    set e := Equiv.ofBijective (T g) (hbij g) with he
    have hform : ∀ z : A, Tpow hbij g (-(n : ℤ)) z = (e ^ n).symm z := by
      intro z
      unfold Tpow
      rw [zpow_neg, zpow_natCast]
      rfl
    rw [hform, hform, hform]
    apply (e ^ n).injective
    rw [Equiv.apply_symm_apply]
    have haddn : ∀ u v : A, (e ^ n) (u + v) = (e ^ n) u + (e ^ n) v := by
      intro u v
      have := hnat n u v
      unfold Tpow at this
      rwa [zpow_natCast] at this
    rw [haddn, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

include hadd hbij in
omit [Group G] [Fintype G] in
theorem tpow_zero (g : G) (j : ℤ) : Tpow hbij g j 0 = 0 := by
  have h := tpow_add hadd hbij g j 0 0
  simpa using h

include hadd hbij in
omit [Group G] [Fintype G] in
theorem tpow_sub (g : G) (j : ℤ) (x y : A) :
    Tpow hbij g j (x - y) = Tpow hbij g j x - Tpow hbij g j y := by
  have h : Tpow hbij g j x
      = Tpow hbij g j (x - y) + Tpow hbij g j y := by
    rw [← tpow_add hadd hbij]
    congr 1
    abel
  rw [h]
  abel

include hadd hbij in
omit [Group G] [Fintype G] in
/-- `Tpow` of a nonzero element is nonzero (it is a bijection
fixing `0`). -/
theorem tpow_ne_zero (g : G) (j : ℤ) {x : A} (hx : x ≠ 0) :
    Tpow hbij g j x ≠ 0 := by
  intro h
  apply hx
  have hinj : Function.Injective
      (Equiv.ofBijective (T g) (hbij g) ^ j) :=
    Equiv.injective _
  apply hinj
  show Tpow hbij g j x = Tpow hbij g j 0
  rw [h, tpow_zero hadd hbij]

include hadd hbij in
omit [Group G] [Fintype G] in
theorem tpow_sum (g : G) (j : ℤ) (s : Finset ℤ) (f : ℤ → A) :
    Tpow hbij g j (∑ i ∈ s, f i) = ∑ i ∈ s, Tpow hbij g j (f i) := by
  induction s using Finset.induction with
  | empty => simp [tpow_zero hadd hbij]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, tpow_add hadd hbij, ih]

end TpowProperties

/-- The paper's function `F(g) = Σ_{j∈J} T_g^j a_j`. -/
noncomputable def F (hbij : ∀ g, Function.Bijective (T g))
    (J : Finset ℤ) (a : ℤ → A) (g : G) : A :=
  ∑ j ∈ J, Tpow hbij g j (a j)

/-- The support of `F J a`, as a finset of group elements. -/
noncomputable def supp (hbij : ∀ g, Function.Bijective (T g))
    (J : Finset ℤ) (a : ℤ → A) : Finset G :=
  Finset.univ.filter (fun g => F hbij J a g ≠ 0)

section SupportLemma

variable (hadd : ∀ g x y, T g (x + y) = T g x + T g y)
  (hcomp : ∀ g b x, T (g * b) x = T b (T g x))
  (hcomm : ∀ g b x, T g (T b x) = T b (T g x))
  (hbij : ∀ g, Function.Bijective (T g))

include hadd hcomp hcomm hbij in
omit [Fintype G] in
/-- The twisted difference `Δ_{b,s}F(g) = F(gb) − T_b^s F(g)` is
again of the same form, with the index `s` removed and new
coefficients `a'_j = T_b^j a_j − T_b^s a_j`: the term `j = s`
disappears. -/
theorem twisted_difference (J : Finset ℤ) (a : ℤ → A) (b : G)
    {s : ℤ} (hs : s ∈ J) (g : G) :
    F hbij J a (g * b) - Tpow hbij b s (F hbij J a g)
      = F hbij (J.erase s)
          (fun j => Tpow hbij b j (a j) - Tpow hbij b s (a j)) g := by
  have hterm : ∀ j : ℤ,
      Tpow hbij b j (Tpow hbij g j (a j))
          - Tpow hbij b s (Tpow hbij g j (a j))
        = Tpow hbij g j
            (Tpow hbij b j (a j) - Tpow hbij b s (a j)) := by
    intro j
    rw [tpow_sub hadd hbij, tpow_commute hcomm hbij g b j j,
      tpow_commute hcomm hbij g b j s]
  unfold F
  show (∑ j ∈ J, Tpow hbij (g * b) j (a j))
        - Tpow hbij b s (∑ j ∈ J, Tpow hbij g j (a j))
      = ∑ j ∈ J.erase s, Tpow hbij g j
          (Tpow hbij b j (a j) - Tpow hbij b s (a j))
  rw [tpow_sum hadd hbij, ← Finset.sum_sub_distrib]
  have hsum : (∑ j ∈ J,
        (Tpow hbij (g * b) j (a j)
          - Tpow hbij b s (Tpow hbij g j (a j))))
      = ∑ j ∈ J, Tpow hbij g j
          (Tpow hbij b j (a j) - Tpow hbij b s (a j)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [tpow_mul hcomp hcomm hbij]
    exact hterm j
  rw [hsum, ← Finset.add_sum_erase J _ hs]
  simp [tpow_zero hadd hbij]

include hadd hcomp hcomm hbij in
/-- Auxiliary form of the support lemma, with the exponent
shifted so the induction step is uniform:
`2|G| ≤ 2^{|J|} · |supp F|`. -/
theorem support_aux : ∀ k : ℕ, ∀ J : Finset ℤ, J.card = k →
    ∀ a : ℤ → A, (∃ g, F hbij J a g ≠ 0) →
    2 * Fintype.card G ≤ 2 ^ J.card * (supp hbij J a).card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro J hJ a hF
    -- `J` is nonempty, else `F` would be identically zero.
    obtain ⟨s, hs⟩ : J.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      obtain ⟨g, hg⟩ := hF
      apply hg
      simp [F, hne]
    by_cases hall : ∀ b g : G,
        F hbij J a (g * b) - Tpow hbij b s (F hbij J a g) = 0
    · -- All twisted differences vanish: then
      -- `F(b) = T_b^s F(1)` with `F(1) ≠ 0`, so `F` is nonzero
      -- everywhere and the support is all of `G`.
      have hF1 : F hbij J a 1 ≠ 0 := by
        intro h1
        obtain ⟨g, hg⟩ := hF
        apply hg
        have h := hall g 1
        simpa [h1, tpow_zero hadd hbij] using h
      have hsupp : supp hbij J a = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro b
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
        have h := hall b 1
        simp only [one_mul] at h
        have hFb : F hbij J a b = Tpow hbij b s (F hbij J a 1) :=
          sub_eq_zero.mp h
        rw [hFb]
        exact tpow_ne_zero hadd hbij b s hF1
      rw [hsupp, Finset.card_univ]
      have hcard : 1 ≤ J.card := Finset.card_pos.mpr ⟨s, hs⟩
      have h2 : 2 ≤ 2 ^ J.card := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ J.card :=
            Nat.pow_le_pow_right (by norm_num) hcard
      exact Nat.mul_le_mul_right _ h2
    · -- Some twisted difference is nonzero; induct on it.  Its
      -- support lies in `supp F ∪ supp(F)b⁻¹`, so has at most
      -- twice the size.
      push Not at hall
      obtain ⟨b, g₀, hg₀⟩ := hall
      set a' : ℤ → A :=
        fun j => Tpow hbij b j (a j) - Tpow hbij b s (a j) with ha'
      have hΔ : ∀ g : G, F hbij (J.erase s) a' g
          = F hbij J a (g * b) - Tpow hbij b s (F hbij J a g) :=
        fun g => (twisted_difference hadd hcomp hcomm hbij J a b hs g).symm
      have hcard_erase : (J.erase s).card = J.card - 1 :=
        Finset.card_erase_of_mem hs
      have hlt : (J.erase s).card < k := by
        rw [hcard_erase, ← hJ]
        exact Nat.sub_lt (Finset.card_pos.mpr ⟨s, hs⟩) one_pos
      have ih' := ih (J.erase s).card hlt (J.erase s) rfl a'
        ⟨g₀, by rw [hΔ]; exact hg₀⟩
      -- Support of the difference is at most twice `|supp F|`.
      have hsupp_le : (supp hbij (J.erase s) a').card
          ≤ 2 * (supp hbij J a).card := by
        have hsub : supp hbij (J.erase s) a'
            ⊆ supp hbij J a ∪ (supp hbij J a).image (· * b⁻¹) := by
          intro g hg
          simp only [supp, Finset.mem_filter, Finset.mem_univ,
            true_and] at hg
          rw [hΔ] at hg
          by_cases hgb : F hbij J a (g * b) ≠ 0
          · apply Finset.mem_union_right
            apply Finset.mem_image.mpr
            exact ⟨g * b, by
              simp only [supp, Finset.mem_filter, Finset.mem_univ,
                true_and]
              exact hgb, by group⟩
          · apply Finset.mem_union_left
            simp only [supp, Finset.mem_filter, Finset.mem_univ,
              true_and]
            intro hg0
            apply hg
            simp [not_not.mp hgb, hg0, tpow_zero hadd hbij]
        calc (supp hbij (J.erase s) a').card
            ≤ (supp hbij J a ∪ (supp hbij J a).image (· * b⁻¹)).card :=
              Finset.card_le_card hsub
          _ ≤ (supp hbij J a).card
                + ((supp hbij J a).image (· * b⁻¹)).card :=
              Finset.card_union_le _ _
          _ ≤ (supp hbij J a).card + (supp hbij J a).card :=
              Nat.add_le_add_left Finset.card_image_le _
          _ = 2 * (supp hbij J a).card := by ring
      -- Combine: `2|G| ≤ 2^{|J|-1} · |supp Δ| ≤ 2^{|J|} · |supp F|`.
      have hpow : 2 ^ (J.erase s).card * 2 = 2 ^ J.card := by
        rw [hcard_erase]
        have hcard : 1 ≤ J.card := Finset.card_pos.mpr ⟨s, hs⟩
        conv_rhs => rw [← Nat.sub_add_cancel hcard]
        rw [pow_succ]
      calc 2 * Fintype.card G
          ≤ 2 ^ (J.erase s).card * (supp hbij (J.erase s) a').card := ih'
        _ ≤ 2 ^ (J.erase s).card * (2 * (supp hbij J a).card) :=
            Nat.mul_le_mul_left _ hsupp_le
        _ = 2 ^ J.card * (supp hbij J a).card := by
            rw [← mul_assoc, hpow]

include hadd hcomp hcomm hbij in
/-- **Support lemma** (integer form): if
`F(g) = Σ_{j∈J} T_g^j a_j` is not identically zero, then
`|G| ≤ 2^{|J|-1} · |supp F|`. -/
theorem support_lemma (J : Finset ℤ) (a : ℤ → A)
    (hF : ∃ g, F hbij J a g ≠ 0) :
    Fintype.card G ≤ 2 ^ (J.card - 1) * (supp hbij J a).card := by
  have hJ : J.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨g, hg⟩ := hF
    apply hg
    simp [F, hne]
  have hcard : 1 ≤ J.card := Finset.card_pos.mpr hJ
  have h := support_aux hadd hcomp hcomm hbij J.card J rfl a hF
  have hpow : 2 ^ J.card = 2 * 2 ^ (J.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hcard]
    rw [pow_succ]
    ring
  rw [hpow, mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by norm_num)

include hadd hcomp hcomm hbij in
/-- **Support lemma** (proportion form, as in the paper): the
support proportion of a nonzero `F(g) = Σ_{j∈J} T_g^j a_j` on the
finite group `G` is at least `2^{-(|J|-1)}`. -/
theorem support_proportion (J : Finset ℤ) (a : ℤ → A)
    (hF : ∃ g, F hbij J a g ≠ 0) :
    1 / (2 : ℚ) ^ (J.card - 1)
      ≤ (supp hbij J a).card / Fintype.card G := by
  have h := support_lemma hadd hcomp hcomm hbij J a hF
  have hG : (0 : ℚ) < Fintype.card G := by
    exact_mod_cast Fintype.card_pos
  have hpow : (0 : ℚ) < (2 : ℚ) ^ (J.card - 1) := by positivity
  rw [le_div_iff₀ hG, div_mul_eq_mul_div, one_mul, div_le_iff₀ hpow]
  have h' : (Fintype.card G : ℚ)
      ≤ (2 : ℚ) ^ (J.card - 1) * (supp hbij J a).card := by
    exact_mod_cast h
  calc (Fintype.card G : ℚ)
      ≤ (2 : ℚ) ^ (J.card - 1) * (supp hbij J a).card := h'
    _ = (supp hbij J a).card * (2 : ℚ) ^ (J.card - 1) := by ring

end SupportLemma

end PowerEquationGaps
