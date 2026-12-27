import KYWBaseClosure
import KYWActualLiftCodes
import KYCodedPositiveZF

namespace KYGroundModel.Positive

open KYForcingNames
open KYForcingNames.Atomic (GenericOver obligations)
open KaragilaYuan.InternalLos
open UniformSupportChoice.ActualNameBridge
open KYGroundModel.BoundedUltrapower KYGroundModel.WBaseClosure
open KYFinalRank
open scoped FirstOrder

universe u v
variable {P I : Type u} {G : Type v} [Preorder P] [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
variable {N : Ambient.Target.{u}}

local notation "W₀" => WType V (acceptable H) F
local notation "X" => (actualW V H F)

/-- Actual W endpoint using only the genuine elementary lift and its seed.
All source-model code/closure obligations of the internal Łoś argument,
the natural sequence application and identity function, and the actual
index powerset follow from the same W's ZF. -/
theorem actual_mathlib_coded_from_liftCore {top : P} (ht : top ∈ F)
    (htop : ∀ g : G, g • top = top)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (groundAction : ∀ (g : G) a, V.admits a → V.admits (g • a))
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    (groundSep : GroundSeparation V (Generated H))
    (sepGeneric : GenericOver
      (FirstOrder.obligations (admittedHS V (Generated H)) (admittedHS V (Generated H))) F)
    (idx : I → ZFSet.{u}) (K : W₀) (hidx : Function.Injective idx)
    (idxExact : ∀ a : ZFSet.{u}, a ∈ K.val ↔ ∃ i, idx i = a)
    (J : LiftCore K N)
    (U : W₀)
    (derived : ∀ A : W₀, WMem A U ↔ A.val ⊆ K.val ∧ N.rel J.seed (J.j A))
    (C : GroundCodeClosure V top idx natSet)
    (generic : ∀ family, GenericOver
      (obligations (choicePool top idx family) ∪ codeObligations H I) F)
    (tables : ∀ (D : I → ZFSet.{u}) (family : Name P),
      V.admits family → Name.HS (acceptable H) family →
      ∀ (hrows : ∀ i, ZFSet.pair (idx i) (D i) ∈ Name.val F family)
        (hfun : ∀ i v, ZFSet.pair (idx i) v ∈ Name.val F family → v = D i)
        (m : ℕ) (hm : UniformSupportChoice.FixedAt H m family),
      GroundChoiceTables C
        (groundFormulasFromSelected V ht htop ord groundAction hH hnorm idx D family
          hrows hfun (generic family) m hm))
    {κ : Cardinal.{u}} (indexOrdinal : K.val = κ.ord.toZFSet)
    (indexInfinite : Ordinal.omega0 < κ.ord)
    (fixLift : ∀ x : W₀, WMem x K → Ambient.toZFSet (J.j x).val = x.val)
    (seedValue : Ambient.toZFSet J.seed.val = κ.ord.toZFSet)
    (model : ZFSyntax.WModelOfZF (WMem (V := V) (S := acceptable H) (F := F))) :
    ∃ target graph : W₀, TransitivePart (target.val : Set ZFSet.{u}) ∧
      ∃ j : rankPart X κ.ord ↪ₑ[memLanguage] (target.val : Set ZFSet.{u}),
        (∀ z, z ∈ graph.val ↔ ∃ a : rankPart X κ.ord, z = ZFSet.pair a.val (j a).val) ∧
        (∀ (b : rankPart X κ.ord) (β : Ordinal.{u}), β < κ.ord →
          b.val = β.toZFSet → (j b).val = b.val) ∧
        (∀ b : rankPart X κ.ord, b.val = κ.ord.toZFSet →
          (j b).val.IsOrdinal ∧ κ.ord.toZFSet ∈ (j b).val ∧ (j b).val ≠ b.val) := by
  have hX : Tr X := by
    intro a b hab hb
    exact transitive hb hab
  have hModel : ZFSyntax.WModelOfZF (@Mem X) := model
  let empty : W₀ := ⟨∅,GroundDischarge.empty_ground (evaluatedSetCarrier V H F) model⟩
  obtain ⟨power,hPower⟩ := powers_of_zf hX hModel K
  have inK (i : I) : idx i ∈ K.val := (idxExact _).2 ⟨i,rfl⟩
  let O := WCodeOperations_of_modelOfZF V H F model idx K inK
  let L := baseClosure_of_modelOfZF V H F model idx K inK O
  let JJ := liftCodingFromCore model O K inK (fun a h => (idxExact a.val).1 h) J
  have idOK : (groundData O).GraphOK (fun i x => x = JJ.indexCode i) :=
    identityGraph_of_modelOfZF model K inK JJ.indexCode (fun _ => rfl)
  have hω : ωSet ∈ K.val :=
    indexOrdinal.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 indexInfinite
  have htrans : K.val.IsTransitive :=
    indexOrdinal.symm ▸ (ZFSet.isOrdinal_toZFSet κ.ord).isTransitive
  let omega := omegaBelow K hω
  let nn := naturalBelow K hω
  have derived' (A : W₀) : WMem A U ↔ WMem A power ∧ N.rel JJ.seed (JJ.j A) :=
    (derived A).trans (((hPower A).symm).and Iff.rfl)
  exact actual_mathlib_coded_ZF ht htop ord groundAction hH hnorm groundSep sepGeneric
    JJ hidx (fun _ => rfl) U empty power omega rfl hPower derived' nn
    (sourceNaturals K hω) (targetNaturals JJ hω htrans fixLift)
    (sequenceApplication model JJ (fun _ => rfl) nn (naturalBelow_inj K hω))
    C generic tables L indexOrdinal idOK fixLift seedValue model

#print axioms actual_mathlib_coded_from_liftCore

end KYGroundModel.Positive
