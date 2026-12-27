import KYZFSchemas
import KYLosForcingBridge
import KYReplacement

/-! Assemble the verified axiom proofs on the same actual W. This theorem
is conditional on the explicit coded-ground construction operations and
forcing genericity obligations, not on ZF holding in W. -/

namespace KYGroundModel

open KYForcingNames
open KYForcingNames.Atomic (GenericOver)
open KaragilaYuan

universe u v

variable {P : Type u} [Preorder P] {G : Type v} [Group G] [MulAction G P] [Small.{u} G]

/-- The unique quantifier pool used throughout the model construction. -/
abbrev ZFPool (C : CodedGround P) (H : ℕ → Subgroup G) : Set (Name P) :=
  admittedHS C.arena (Generated H)

/-- The exact F-independent collection and root-admission input for one
domain, formula and tuple of admitted parameter names. -/
structure GroundReplacementInput (C : CodedGround P) (H : ℕ → Subgroup G)
    {n : ℕ} (φ : FirstOrder.Formula (n+2)) (ρ : Fin n → Name P) (x : Name P) where
  pool : Set (Name P)
  small : Small.{u} pool
  admitted : pool ⊆ ZFPool C H
  witnesses : WitnessCollection (ZFPool C H) pool φ ρ x
  imageGround : letI : Small.{u} pool := small
                ∀ m : ℕ, C.arena.admits
                  (imageName (ZFPool C H) (orbitPool (H m) pool) φ ρ x)

/-- Concrete coded-ground preconditions. The only semantic premise is generic
meeting of the explicit syntactic dense obligations. The other hypotheses
control the ground arena, its coded operations, and their admitted outputs. -/
structure GroundZFInputs (C : CodedGround P) (H : ℕ → Subgroup G) (F : Set P) (p₀ : P) where
  decreasing : Antitone H
  normal : ∀ n, (H n).Normal
  groundAction : ∀ (g : G) x, C.arena.admits x → C.arena.admits (g • x)
  orderAction : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q
  topFixed : ∀ g : G, g • p₀ = p₀
  topActive : p₀ ∈ F
  emptyAdmitted : C.arena.admits (Name.check p₀ (∅ : ZFSet.{u}))
  omegaAdmitted : C.arena.admits (Name.check p₀ ZFSet.omega.{u})
  basicCodes : GroundCodeOps C p₀
  powerCodes : PowerNames.GroundPowerOps C H
  separation : GroundSeparation C.arena (Generated H)
  generic : GenericOver (FirstOrder.obligations (ZFPool C H) (ZFPool C H)) F
  collect : ∀ {n : ℕ} (φ : FirstOrder.Formula (n+2)) (ρ : Fin n → Name P) (x : Name P),
    FirstOrder.EnvIn (ZFPool C H) ρ → x ∈ ZFPool C H →
    Nonempty (GroundReplacementInput C H φ ρ x)

private theorem replacement_los (C : CodedGround P) (H : ℕ → Subgroup G)
    (F : Set P) (p₀ : P) (D : GroundZFInputs C H F p₀) {n : ℕ}
    (φ : InternalLos.Formula (n+2)) (σ : Fin n → WType C.arena (Generated H) F)
    (a : WType C.arena (Generated H) F) :
    (∀ x, WMem x a → ∃ y, InternalLos.realize WMem φ (InternalLos.extend y (InternalLos.extend x σ)) ∧
      ∀ z, InternalLos.realize WMem φ (InternalLos.extend z (InternalLos.extend x σ)) → z = y) →
    ∃ b, ∀ y, WMem y b ↔ ∃ x, WMem x a ∧
      InternalLos.realize WMem φ (InternalLos.extend y (InternalLos.extend x σ)) := by
  intro totalUnique
  obtain ⟨ρ, hρ, rfl⟩ := exists_realizeEnv C.arena (Generated H) F σ
  obtain ⟨x, hx, hval⟩ := (inW_iff_image C.arena (Generated H) F _).mp a.2
  let T := WType C.arena (Generated H) F
  let ψ := translateFormula φ
  let R := fun (u v : T) ↦ SatW C.arena (Generated H) F ψ
    (binaryEnv u v (realizeEnv C.arena (Generated H) F ρ hρ))
  have hR (u v : T) :
      R u v ↔ InternalLos.realize WMem φ
        (InternalLos.extend v (InternalLos.extend u (realizeEnv C.arena (Generated H) F ρ hρ))) :=
    satW_translate C.arena (Generated H) F φ _
  have hp (u : T) : u.1 ∈ Name.val F x ↔ WMem u a := by
    rw [hval]
    rfl
  obtain ⟨Q⟩ := D.collect ψ ρ x hρ hx
  have hSmall : Small.{u} Q.pool := Q.small
  have htotal (u : T) (hu : u.1 ∈ Name.val F x) : ∃ v : T, R u v := by
    obtain ⟨v, hv, _⟩ := totalUnique u ((hp u).mp hu)
    exact ⟨v, (hR u v).mpr hv⟩
  have hsingle (u : T) (hu : u.1 ∈ Name.val F x) (v w : T)
      (hv : R u v) (hw : R u w) : v = w := by
    obtain ⟨t, _, ht⟩ := totalUnique u ((hp u).mp hu)
    exact (ht v ((hR u v).mp hv)).trans (ht w ((hR u w).mp hw)).symm
  obtain ⟨b, hb⟩ := replacement_actualW C.arena H F D.decreasing D.normal D.groundAction
    D.orderAction D.generic ψ ρ x hρ hx Q.pool Q.admitted Q.witnesses Q.imageGround htotal hsingle
  refine ⟨b, fun y ↦ (hb y).trans ?_⟩
  exact exists_congr (fun u ↦ (hp u).and (hR u y))

/-- The actual W associated with the coded ground satisfies every axiom
of the specified ZF presentation, including all pure first-order instances
of Separation and Replacement, with arbitrary finite parameters. No
inner-model/large-cardinal instantiation of the ground inputs is asserted. -/
theorem actual_W_modelOfZF (C : CodedGround P) (H : ℕ → Subgroup G)
    (F : Set P) (p₀ : P) (D : GroundZFInputs C H F p₀) :
    ZFSyntax.WModelOfZF (WMem (V := C.arena) (S := Generated H) (F := F)) := by
  intro φ hφ
  cases hφ with
  | extensionality => exact Axioms.extensionality_in_W C.arena (Generated H) F
  | foundation => exact Axioms.foundation_in_W C.arena (Generated H) F
  | empty => exact Axioms.empty_in_W C.arena H F p₀ D.topFixed D.topActive D.emptyAdmitted
  | pairing =>
    exact Axioms.pairing_in_W C.arena H F p₀ D.decreasing D.topFixed D.topActive
      D.basicCodes.pair_admitted
  | union =>
    exact Axioms.union_in_W C.arena H F D.orderAction D.generic.up D.generic.directed
      D.basicCodes.union_admitted
  | power =>
    exact PowerNames.power_in_W_of_separation C H D.powerCodes D.decreasing D.normal
      D.groundAction D.orderAction F p₀ D.topFixed D.topActive D.separation D.generic
  | infinity =>
    exact PowerNames.Pure.infinity_in_W C.arena H F p₀ D.topFixed D.topActive D.omegaAdmitted
  | separation ψ =>
    apply (ZFSyntax.realize_allClose _ _).mpr
    intro ρ
    exact (ZFSyntax.realize_axSeparation _ ψ ρ).mpr
      (separation_los_internal C.arena H F D.decreasing D.normal D.groundAction
        D.orderAction D.separation D.generic ψ ρ)
  | replacement ψ =>
    apply (ZFSyntax.realize_allClose _ _).mpr
    intro ρ
    exact (ZFSyntax.realize_axReplacement _ ψ ρ).mpr (replacement_los C H F p₀ D ψ ρ)

#print axioms actual_W_modelOfZF

end KYGroundModel
