import Spectra

namespace HKSS

/-- The hypotheses of Knight's exact-spectrum theorem, recorded only as
its two instantiated conclusions about exact spectra. For nontrivial
structures these identify the exact degree spectrum with the collection
of oracles computing some presentation. This library independently proves
the envelope's nontriviality (ClosureCopy.nontrivial). -/
structure ExactSpectrumBridge {ι : Type} (O : ι → OracleClass) (A : Heyting Nat)
    (exactH exactC : ι → Prop) : Prop where
  heyting : ∀ d, exactH d ↔ ∃ X : HCopy A,(O d).hOps X.alg
  closure : ∀ d, exactC d ↔ ∃ D : ClosureCopy A,(O d).cOps D

/-- The HKSS invariant transfer, with exact computational assumptions made
explicit. All dimensions refer to the actual quotient types of copies
modulo relative computable isomorphism, including named finite tuples.
Relation-degree spectra quantify over all presentations and all measuring
oracles; intrinsic c.e. is also quantified over every computable copy. -/
structure HKSSInvariantTransfer {ι : Type} (O : ι → OracleClass)
    (rules : ∀ d, OracleRules (O d)) (base : ι) (A : Heyting Nat)
    (exactH exactC : ι → Prop) : Prop where
  spectrum : ∀ d, exactH d ↔ exactC d
  dimension : ∀ d, ∃ f : (rules d).HDimension A → (rules d).CDimension A,
    Function.Injective f ∧ Function.Surjective f
  namedDimension : ∀ d (xs : List Nat),
    ∃ f : Quotient ((rules d).HNamedSetoid A xs) → Quotient ((rules d).CNamedSetoid A xs),
      Function.Injective f ∧ Function.Surjective f
  relationSpectrum : ∀ R S : Nat → Prop,
    (∃ X : HCopy A,(O base).hOps X.alg ∧ SameRelDegree O (X.relation R) S) ↔
    (∃ D : ClosureCopy A,(O base).cOps D ∧ SameRelDegree O (D.relation R) S)
  intrinsicCE : ∀ R : Nat → Prop,
    (∀ X : HCopy A,(O base).hOps X.alg → (O base).enumerable (X.relation R)) ↔
    (∀ D : ClosureCopy A,(O base).cOps D → (O base).enumerable (D.relation R))

theorem hkss_invariant_transfer {ι : Type} (O : ι → OracleClass)
    (rules : ∀ d, OracleRules (O d)) (base : ι) (below : ∀ d,OracleBelow (O base) (O d))
    (A : Heyting Nat) (exactH exactC : ι → Prop)
    (knight : ExactSpectrumBridge O A exactH exactC) :
    HKSSInvariantTransfer O rules base A exactH exactC where
  spectrum := fun d => (knight.heyting d).trans (((rules d).oracleSpectrum_iff A).trans (knight.closure d).symm)
  dimension := fun d => (rules d).dimension_bijection A
  namedDimension := fun d xs => (rules d).named_dimension_bijection A xs
  relationSpectrum := relation_degree_spectrum O rules base below A
  intrinsicCE := (rules base).intrinsic_ce_iff A

/-- An abstract original-profile match supplied by the Heyting HKSS theorem
can be transported to the closure profile. In particular the diagram
transfer is not contingent on the original structure being computable.

The external source theorem supplies the Heyting-side match; the actual
degree spectra, dimensions, constant-expansion dimensions and relation
spectra of arbitrary source structures are not formalized in this file. -/
theorem transfer_matching_spectrum {ι : Type} {O : ι → OracleClass}
    {rules : ∀ d, OracleRules (O d)} {base : ι} {A : Heyting Nat}
    {exactH exactC profile : ι → Prop}
    (h : HKSSInvariantTransfer O rules base A exactH exactC)
    (matchH : ∀ d, profile d ↔ exactH d) : ∀ d, profile d ↔ exactC d :=
  fun d => (matchH d).trans (h.spectrum d)

theorem transfer_matching_dimension {ι : Type} {O : ι → OracleClass}
    {rules : ∀ d, OracleRules (O d)} {base : ι} {A : Heyting Nat}
    {exactH exactC : ι → Prop}
    (h : HKSSInvariantTransfer O rules base A exactH exactC)
    (d : ι) (X : Type)
    (g : X → (rules d).HDimension A) (hg : Function.Injective g) (hs : Function.Surjective g) :
    ∃ f : X → (rules d).CDimension A, Function.Injective f ∧ Function.Surjective f := by
  obtain ⟨f,hf,hfs⟩ := h.dimension d
  refine ⟨f ∘ g,fun a b he => hg (hf he),?_⟩
  intro y
  obtain ⟨z,rfl⟩ := hfs y
  obtain ⟨x,rfl⟩ := hs z
  exact ⟨x,rfl⟩

theorem transfer_matching_named {ι : Type} {O : ι → OracleClass}
    {rules : ∀ d, OracleRules (O d)} {base : ι} {A : Heyting Nat}
    {exactH exactC : ι → Prop}
    (h : HKSSInvariantTransfer O rules base A exactH exactC)
    (d : ι) (xs : List Nat) (X : Type)
    (g : X → Quotient ((rules d).HNamedSetoid A xs))
    (hg : Function.Injective g) (hs : Function.Surjective g) :
    ∃ f : X → Quotient ((rules d).CNamedSetoid A xs),
      Function.Injective f ∧ Function.Surjective f := by
  obtain ⟨f,hf,hfs⟩ := h.namedDimension d xs
  refine ⟨f ∘ g,fun a b he => hg (hf he),?_⟩
  intro y
  obtain ⟨z,rfl⟩ := hfs y
  obtain ⟨x,rfl⟩ := hs z
  exact ⟨x,rfl⟩

theorem transfer_matching_relation {ι : Type} {O : ι → OracleClass}
    {rules : ∀ d, OracleRules (O d)} {base : ι} {A : Heyting Nat}
    {exactH exactC : ι → Prop}
    (h : HKSSInvariantTransfer O rules base A exactH exactC)
    (R : Nat → Prop) (profile : (Nat → Prop) → Prop)
    (matchH : ∀ S, profile S ↔ ∃ X : HCopy A,(O base).hOps X.alg ∧ SameRelDegree O (X.relation R) S)
    (ceH : ∀ X : HCopy A,(O base).hOps X.alg → (O base).enumerable (X.relation R)) :
    (∀ S,profile S ↔ ∃ D : ClosureCopy A,(O base).cOps D ∧ SameRelDegree O (D.relation R) S) ∧
    (∀ D : ClosureCopy A,(O base).cOps D → (O base).enumerable (D.relation R)) :=
  ⟨fun S => (matchH S).trans (h.relationSpectrum R S),(h.intrinsicCE R).mp ceH⟩

#print axioms hkss_invariant_transfer
#print axioms transfer_matching_named
#print axioms transfer_matching_relation
end HKSS
