import KYConcreteGroundOmega
import KYGroundReplacementInput

/-! Complete actual symmetric W ZF theorem for a canonical transitive
ground, with no code-closure or forcing calculus hypotheses. The actual
ground model and generic filter are inputs. This is not yet an abstract
consistency transfer over arbitrary possibly ill-founded models. -/
namespace KYGroundModel.GroundForcing

open KYForcingNames GroundDischarge

universe u v
variable {P : Type u} [Preorder P] {G : Type v} [Group G] [MulAction G P] [Small.{u} G]

/-- The same actual W satisfies all ZF sentences of the fixed presentation,
with the full Separation and Replacement schemas. Every internal code
operation and every used forcing truth obligation is derived from the
ordinary ground ZF and its actual coded forcing system. -/
theorem fully_concrete_W_modelOfZF (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)
    (F : Set P) (p₀ : P)
    (hH : Antitone H) (hNormal : ∀ n, (H n).Normal)
    (hOrder : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (hFixed : ∀ g : G, g • p₀ = p₀) (hActive : p₀ ∈ F)
    (up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F)
    (dir : ∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q)
    (meet : ∀ E ∈ GroundConditionSets (CanonicalDecoder.codedGround enc inj V hV) enc,
      (∀ q : P, ∃ r ≤ q, r ∈ E) → ∃ q ∈ F, q ∈ E) :
    ZFSyntax.WModelOfZF
      (WMem (V := (CanonicalDecoder.codedGround enc inj V hV).arena) (S := Generated H) (F := F)) :=
  concrete_W_modelOfZF_of_collect enc inj V hV M H D F p₀ hH hNormal hOrder hFixed hActive
    ⟨p₀,hActive⟩ up dir meet
    (fun {n} ↦ GroundCollection.ground_collect enc inj V hV M H D n)

#print axioms fully_concrete_W_modelOfZF

end KYGroundModel.GroundForcing
