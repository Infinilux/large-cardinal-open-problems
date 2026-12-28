import Mathlib.Algebra.Field.Rat
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Data.Rat.Encodable
import Mathlib.Basic.Denumerable
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Schembecker Question 9: no cofinitary representation of the full symmetric group

Source: Lukas Schembecker, *Isomorphism types of definable (maximal)
cofinitary groups*, arXiv:2512.24318v1, Question 9.
This formalizes the paper proof using commuting rational translations
and independent transpositions. All permutations are arbitrary bijections,
not only finite-support permutations.
-/

namespace NoCofinitaryRepresentation

open Equiv Function
open scoped Classical

/-- Any homomorphism from the additive rational group to a finite group is trivial. -/
theorem rational_hom_finite_trivial {G : Type*} [Group G] [Finite G]
    (f : Multiplicative ℚ →* G) (q : Multiplicative ℚ) : f q = 1 := by
  let d := Nat.card G
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.card_pos (α := G)))
  let r := Multiplicative.ofAdd (q.toAdd / (d : ℚ))
  have hr : r ^ d = q := by
    change Multiplicative.ofAdd (d • (q.toAdd / (d : ℚ))) = q
    rw [nsmul_eq_mul, mul_div_cancel₀ _ hd]
    rfl
  rw [← hr, map_pow]
  exact pow_card_eq_one'

/-- Consequently every finite orbit of a rational group action is pointwise fixed. -/
theorem finite_orbit_fixed {X : Type*} [MulAction (Multiplicative ℚ) X]
    {x : X} (h : (MulAction.orbit (Multiplicative ℚ) x).Finite) (q : Multiplicative ℚ) :
    q • x = x := by
  let O := MulAction.orbit (Multiplicative ℚ) x
  let _ : Finite O := h.to_subtype
  let u : O := ⟨x, MulAction.mem_orbit_self x⟩
  have hfix : MulAction.toPermHom (Multiplicative ℚ) O q = 1 :=
    rational_hom_finite_trivial _ q
  have he := congrArg (fun p : Equiv.Perm O => (p u : O)) hfix
  exact congrArg Subtype.val he

/-- A countably infinite model of the source permutation domain:
the first summand carries rational translations, the second independent swaps. -/
abbrev Domain := ℚ ⊕ (ℕ × Bool)

def translation : Multiplicative ℚ →* Equiv.Perm Domain where
  toFun q := Equiv.sumCongr (Equiv.addLeft q.toAdd) (Equiv.refl _)
  map_one' := by
    ext x
    cases x with
    | inl r => change Sum.inl (0 + r) = Sum.inl r; simp
    | inr p => rfl
  map_mul' q r := by
    ext x
    cases x with
    | inl t =>
      change Sum.inl ((q.toAdd + r.toAdd) + t) = Sum.inl (q.toAdd + (r.toAdd + t))
      rw [add_assoc]
    | inr p => rfl

theorem translation_injective : Injective translation := by
  intro q r h
  have he := congrArg (fun p : Equiv.Perm Domain => p (Sum.inl (0 : ℚ))) h
  change Sum.inl (q.toAdd + 0) = Sum.inl (r.toAdd + 0) at he
  simpa using he

/-- Swap each pair indicated by the binary sequence `s`. -/
def pairFlip (s : ℕ → Bool) : Equiv.Perm (ℕ × Bool) where
  toFun p := (p.1, if s p.1 then !p.2 else p.2)
  invFun p := (p.1, if s p.1 then !p.2 else p.2)
  left_inv := by
    rintro ⟨n,b⟩
    cases hs : s n <;> simp [hs]
  right_inv := by
    rintro ⟨n,b⟩
    cases hs : s n <;> simp [hs]

def flips (s : ℕ → Bool) : Equiv.Perm Domain :=
  Equiv.sumCongr (Equiv.refl _) (pairFlip s)

theorem flips_injective : Injective flips := by
  intro s t h
  funext n
  have he := congrArg (fun p : Equiv.Perm Domain => p (Sum.inr (n,false))) h
  change Sum.inr (n, if s n then !false else false) =
    Sum.inr (n, if t n then !false else false) at he
  cases hs : s n <;> cases ht : t n <;> simp_all

theorem flips_translation_commute (s : ℕ → Bool) (q : Multiplicative ℚ) :
    flips s * translation q = translation q * flips s := by
  ext x
  cases x <;> rfl

/-- Cantor's diagonal argument, so the independent flips cannot inject into the
countable set of possible images of one point. -/
theorem binary_sequences_uncountable : Uncountable (ℕ → Bool) := by
  apply uncountable_iff_forall_not_surjective.mpr
  intro f hf
  obtain ⟨n, hn⟩ := hf (fun m => !(f m m))
  have he := congrFun hn n
  cases h : f n n <;> simp [h] at he

/-- In a cofinitary representation two distinct group elements agree only
at finitely many points. -/
theorem finite_agreement {G : Type*} [Group G]
    (ρ : G →* Equiv.Perm ℕ)
    (hcof : ∀ g : G, g ≠ 1 → {x : ℕ | ρ g x = x}.Finite)
    {a b : G} (hab : a ≠ b) :
    {x : ℕ | ρ a x = ρ b x}.Finite := by
  have hnon : a⁻¹ * b ≠ 1 := by
    intro h
    exact hab (inv_mul_eq_one.mp h)
  apply (hcof _ hnon).subset
  intro x hx
  change ρ a x = ρ b x at hx
  change ρ (a⁻¹ * b) x = x
  rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← hx]
  exact (ρ a).symm_apply_apply x

/-- No faithful cofinitary permutation representation of the full permutation
group of the countable disjoint-union domain on the natural numbers. -/
theorem no_representation_domain
    (ρ : Equiv.Perm Domain →* Equiv.Perm ℕ) (hinj : Injective ρ)
    (hcof : ∀ g : Equiv.Perm Domain, g ≠ 1 → {x : ℕ | ρ g x = x}.Finite) :
    False := by
  let q₀ := Multiplicative.ofAdd (1 : ℚ)
  have hq₀ : q₀ ≠ 1 := by
    intro he
    have h : (1 : ℚ) = 0 := congrArg Multiplicative.toAdd he
    exact one_ne_zero h
  have hnon : ρ (translation q₀) ≠ 1 := by
    intro he
    apply hq₀
    apply translation_injective
    apply hinj
    rw [he, map_one, map_one]
  have hex : ∃ x : ℕ, ρ (translation q₀) x ≠ x := by
    by_contra! h
    apply hnon
    ext x
    exact h x
  obtain ⟨x,hx⟩ := hex
  let _ : MulAction (Multiplicative ℚ) ℕ := MulAction.compHom ℕ (ρ.comp translation)
  have horb : (MulAction.orbit (Multiplicative ℚ) x).Infinite := by
    apply Set.not_finite.mp
    intro h
    exact hx (finite_orbit_fixed h q₀)
  let _ : Uncountable (ℕ → Bool) := binary_sequences_uncountable
  obtain ⟨a,b,habx,hab⟩ :=
    Function.not_injective_iff.mp
      (not_injective_uncountable_countable (fun s : ℕ → Bool => ρ (flips s) x))
  have hcomm (s : ℕ → Bool) (q : Multiplicative ℚ) (y : ℕ) :
      ρ (flips s) (ρ (translation q) y) =
      ρ (translation q) (ρ (flips s) y) := by
    have he := congrArg ρ (flips_translation_commute s q)
    rw [map_mul, map_mul] at he
    exact congrArg (fun p : Equiv.Perm ℕ => p y) he
  have hsubset : MulAction.orbit (Multiplicative ℚ) x ⊆
      {y : ℕ | ρ (flips a) y = ρ (flips b) y} := by
    rintro y ⟨q,rfl⟩
    change ρ (flips a) (ρ (translation q) x) =
      ρ (flips b) (ρ (translation q) x)
    rw [hcomm, hcomm, habx]
  have hfin := finite_agreement ρ hcof (fun he => hab (flips_injective he))
  exact horb (hfin.subset hsubset)

/-- The same theorem on the literal full symmetric group of `ℕ`. -/
theorem no_faithful_cofinitary_hom
    (ρ : Equiv.Perm ℕ →* Equiv.Perm ℕ) (hinj : Injective ρ)
    (hcof : ∀ g : Equiv.Perm ℕ, g ≠ 1 → {x : ℕ | ρ g x = x}.Finite) : False := by
  obtain ⟨e⟩ : Nonempty (Domain ≃ ℕ) := nonempty_equiv_of_countable
  let φ := e.permCongrHom
  apply no_representation_domain (ρ.comp φ.toMonoidHom) (hinj.comp φ.injective)
  intro g hg
  exact hcof (φ g) (fun he => hg (φ.injective (he.trans φ.map_one.symm)))

/-- Schembecker's definition: each nonidentity member has finitely many
fixed points. No maximality assumption is required. -/
def IsCofinitary (H : Subgroup (Equiv.Perm ℕ)) : Prop :=
  ∀ g : H, g ≠ 1 → {x : ℕ | (g : Equiv.Perm ℕ) x = x}.Finite

/-- Negative answer to Question 9, including the maximal-cofinitary variant. -/
theorem question_9 :
    ¬ ∃ H : Subgroup (Equiv.Perm ℕ), IsCofinitary H ∧
      Nonempty (Equiv.Perm ℕ ≃* H) := by
  rintro ⟨H,hH,⟨e⟩⟩
  let ρ := H.subtype.comp e.toMonoidHom
  exact no_faithful_cofinitary_hom ρ (Subtype.val_injective.comp e.injective)
    (fun g hg => hH (e g) (fun he => hg (e.injective (he.trans e.map_one.symm))))

#print axioms rational_hom_finite_trivial
#print axioms finite_orbit_fixed
#print axioms binary_sequences_uncountable
#print axioms no_faithful_cofinitary_hom
#print axioms question_9

end NoCofinitaryRepresentation
