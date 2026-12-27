import KYGroundBasicCodes
import KYGroundPowerCandidates
import KYGroundForcingCuts
import KYGroundActionAdmission
import KYZFModel

/-! Assemble the now derived code operations, name-action closure, exact
Separation/Power Set and actual ground genericity. The remaining local
input assumptions here are the admitted check name for ω and the exact
Replacement witness collection; their independent proofs can be passed
directly without changing the model construction. -/
namespace KYGroundModel.GroundForcing

open KYForcingNames GroundDischarge GroundNameAction

universe u v
variable {P : Type u} [Preorder P] {G : Type v} [Group G] [MulAction G P] [Small.{u} G]

noncomputable def groundZFInputs_from_groundZF (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)
    (F : Set P) (p₀ : P)
    (hH : Antitone H) (hNormal : ∀ n, (H n).Normal)
    (hOrder : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (hFixed : ∀ g : G, g • p₀ = p₀) (hActive : p₀ ∈ F)
    (hn : F.Nonempty)
    (up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F)
    (dir : ∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q)
    (meet : ∀ E ∈ GroundConditionSets (CanonicalDecoder.codedGround enc inj V hV) enc,
      (∀ q : P, ∃ r ≤ q, r ∈ E) → ∃ q ∈ F, q ∈ E)
    (omega : (CanonicalDecoder.codedGround enc inj V hV).arena.admits (Name.check p₀ ZFSet.omega.{u}))
    (collect : let C := CanonicalDecoder.codedGround enc inj V hV
      ∀ {n} (φ : FirstOrder.Formula (n+2)) (ρ : Fin n → Name P) (x : Name P),
        FirstOrder.EnvIn (ZFPool C H) ρ → x ∈ ZFPool C H →
        Nonempty (GroundReplacementInput C H φ ρ x)) :
    GroundZFInputs (CanonicalDecoder.codedGround enc inj V hV) H F p₀ where
  decreasing := hH
  normal := hNormal
  groundAction g x hx := canonicalGround_smul_admitted enc inj V hV M g
    (D.actions.specialize _ enc H D.supports g) x hx
  orderAction := hOrder
  topFixed := hFixed
  topActive := hActive
  emptyAdmitted := empty_check_admitted _ M
    (CanonicalDecoder.rootCoding enc inj V hV D.poset.conditions.1 D.poset.conditions.2 D.poset.complete) p₀
  omegaAdmitted := omega
  basicCodes := basicCodes_from_groundZF enc inj V hV M D.poset p₀
  powerCodes := powerCodes_from_groundZF enc inj V hV M H D
  separation := groundSeparation_from_groundZF enc inj V hV M H D
    (CanonicalDecoder.rootCoding enc inj V hV D.poset.conditions.1 D.poset.conditions.2 D.poset.complete)
  generic := genericOver_of_ground_globalMeeting enc inj V hV M H D F hn up dir meet
  collect := collect

/-- Direct model theorem in the same actual W. No separate premises for
the forcing relation, dense obligation eligibility, ground name action,
Pairing, Union, Separation or Power Set. Does not assert the remaining
check-ω or exact Collection proof, nor a transitive model's existence. -/
theorem concrete_W_modelOfZF (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)
    (F : Set P) (p₀ : P)
    (hH : Antitone H) (hNormal : ∀ n, (H n).Normal)
    (hOrder : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (hFixed : ∀ g : G, g • p₀ = p₀) (hActive : p₀ ∈ F)
    (hn : F.Nonempty)
    (up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F)
    (dir : ∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q)
    (meet : ∀ E ∈ GroundConditionSets (CanonicalDecoder.codedGround enc inj V hV) enc,
      (∀ q : P, ∃ r ≤ q, r ∈ E) → ∃ q ∈ F, q ∈ E)
    (omega : (CanonicalDecoder.codedGround enc inj V hV).arena.admits (Name.check p₀ ZFSet.omega.{u}))
    (collect : let C := CanonicalDecoder.codedGround enc inj V hV
      ∀ {n} (φ : FirstOrder.Formula (n+2)) (ρ : Fin n → Name P) (x : Name P),
        FirstOrder.EnvIn (ZFPool C H) ρ → x ∈ ZFPool C H →
        Nonempty (GroundReplacementInput C H φ ρ x)) :
    ZFSyntax.WModelOfZF
      (WMem (V := (CanonicalDecoder.codedGround enc inj V hV).arena) (S := Generated H) (F := F)) :=
  actual_W_modelOfZF _ H F p₀ (groundZFInputs_from_groundZF enc inj V hV M H D F p₀
    hH hNormal hOrder hFixed hActive hn up dir meet omega collect)

#print axioms groundZFInputs_from_groundZF
#print axioms concrete_W_modelOfZF

end KYGroundModel.GroundForcing
