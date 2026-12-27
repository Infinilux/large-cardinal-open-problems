import KYCodedPositive
import KYGroundCodeDischarge
import KYSetRecursion
import KYInternalHierarchy
import KYWFamilyFormation

/-! The auxiliary set operations in the coded positive theorem are ordinary
ZF operations on the same transitive symmetric model. -/
namespace KYGroundModel.BoundedUltrapower

open KaragilaYuan.InternalLos

universe u

variable {X : Set ZFSet.{u}}

/-- Reuse the ordinary set calculations for a transitive ZF class. The
dummy name-code fields are never used and admit no names. -/
def zfSets (X : Set ZFSet.{u}) (hX : Tr X) : CodedGround PEmpty.{u+1} where
  ground := X
  transitive := fun hab hb => hX hab hb
  condCode p := nomatch p
  decode _ := none
  decode_entries := by simp

theorem sep_of_zf (M : ZFSyntax.WModelOfZF (Mem (X := X))) : Sep X := by
  intro n φ ρ a
  exact (ZFSyntax.realize_axSeparation _ φ ρ).1
    ((ZFSyntax.realize_allClose _ _).1 (M _ (.separation φ)) ρ) a

theorem repl_of_zf (M : ZFSyntax.WModelOfZF (Mem (X := X))) : Repl X := by
  intro n φ ρ a h
  apply (ZFSyntax.realize_axReplacement _ φ ρ).1
    ((ZFSyntax.realize_allClose _ _).1 (M _ (.replacement φ)) ρ) a
  intro x hx
  obtain ⟨y,hy,uniq⟩ := h x hx
  exact ⟨y,hy,uniq⟩

theorem pairs_of_zf (hX : Tr X) (M : ZFSyntax.WModelOfZF (Mem (X := X))) : Pairs X :=
  fun a b => GroundDischarge.pair_ground (zfSets X hX) M a.property b.property

theorem products_of_zf (hX : Tr X) (M : ZFSyntax.WModelOfZF (Mem (X := X))) :
    ∀ a b : Elem X, ∃ p : Elem X, p.val = ZFSet.prod a.val b.val := by
  intro a b
  exact ⟨⟨_,GroundDischarge.prod_ground (zfSets X hX) M a.property b.property⟩,rfl⟩

theorem powers_of_zf (hX : Tr X) (M : ZFSyntax.WModelOfZF (Mem (X := X))) :
    ∀ a : Elem X, ∃ p : Elem X, ∀ g : Elem X, Mem g p ↔ g.val ⊆ a.val := by
  intro a
  obtain ⟨p,hp,hs⟩ := GroundDischarge.internal_power_ground (zfSets X hX) M a.property
  exact ⟨⟨p,hp⟩,fun g => (hs g.val).trans (and_iff_right g.property)⟩

/-- For a transitive d we only need d ∪ {d}, not a general transitive closure.
The union is a genuine admitted ZF set. -/
theorem transitive_bound_of_zf (hX : Tr X) (M : ZFSyntax.WModelOfZF (Mem (X := X)))
    (d a₀ : Elem X) (hd : d.val.IsTransitive) (ha₀ : Mem a₀ d) :
    ∃ t : Elem X, Mem d t ∧ Mem a₀ t ∧ t.val.IsTransitive := by
  let C := zfSets X hX
  have hsing := GroundDischarge.singleton_ground C M d.property
  have hpair := GroundDischarge.pair_ground C M d.property hsing
  have hu := GroundDischarge.sUnion_ground C M hpair
  change ZFSet.sUnion ({d.val,{d.val}} : ZFSet.{u}) ∈ X at hu
  let t : Elem X := ⟨d.val ∪ {d.val},by simpa only [ZFSet.sUnion_pair] using hu⟩
  refine ⟨t, ZFSet.mem_union.2 (.inr (ZFSet.mem_singleton.2 rfl)),
    ZFSet.mem_union.2 (.inl ha₀),?_⟩
  intro y hy z hz
  rcases ZFSet.mem_union.1 hy with hy | hy
  · exact ZFSet.mem_union.2 (.inl (hd y hy hz))
  · obtain rfl := ZFSet.mem_singleton.1 hy
    exact ZFSet.mem_union.2 (.inl hz)

end KYGroundModel.BoundedUltrapower

namespace KYGroundModel.Positive

open KYForcingNames
open KYForcingNames.Atomic (GenericOver obligations)
open KaragilaYuan.InternalLos
open UniformSupportChoice.ActualNameBridge
open KYGroundModel.BoundedUltrapower
open KYFinalRank
open scoped FirstOrder

universe u v
variable {P I : Type u} {G : Type v} [Preorder P] [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
variable {idx : I → ZFSet.{u}} {O : WCodeOperations V H F idx}
variable {N : Ambient.Target.{u}}

local notation "W₀" => WType V (acceptable H) F
local notation "X" => (actualW V H F)

/-- Discharge the auxiliary model-closure operations and transitive
bound, family formation, and rank-domain existence from the same actual W's ZF. -/
theorem actual_mathlib_coded_ZF {top : P} (ht : top ∈ F)
    (htop : ∀ g : G, g • top = top)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (groundAction : ∀ (g : G) a, V.admits a → V.admits (g • a))
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    (groundSep : GroundSeparation V (Generated H))
    (sepGeneric : GenericOver
      (FirstOrder.obligations (admittedHS V (Generated H)) (admittedHS V (Generated H))) F)
    (J : LiftCoding (groundData O) WMem N)
    (hidx : Function.Injective idx)
    (indexVal : ∀ i, (J.indexCode i).val = idx i)
    (U empty power omega : W₀) (emptyVal : empty.val = ∅)
    (power_spec : ∀ A : W₀, WMem A power ↔ A.val ⊆ J.indexSet.val)
    (derived : ∀ A : W₀, WMem A U ↔ WMem A power ∧ N.rel J.seed (J.j A))
    (natIdx : ℕ → W₀)
    (sourceNat : ∀ n : W₀, WMem n omega ↔ ∃ k, natIdx k = n)
    (targetNat : ∀ n, N.rel n (J.j omega) → ∃ k, J.j (natIdx k) = n)
    (seqApp : ∀ (seq : W₀) (a : ℕ → W₀),
      (∀ z, z ∈ seq.val ↔ ∃ n, ZFSet.pair (natIdx n).val (a n).val = z) →
      ∀ k y, applicationAt WMem J.application seq (natIdx k) y ↔ y = a k)
    (C : GroundCodeClosure V top idx (fun n => (natIdx n).val))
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
    (L : BaseClosure (groundData O) WMem) {κ : Cardinal.{u}}
    (indexOrdinal : J.indexSet.val = κ.ord.toZFSet)
    (identityOK : (groundData O).GraphOK (fun i x => x = J.indexCode i))
    (fixLift : ∀ x : W₀, WMem x J.indexSet → Ambient.toZFSet (J.j x).val = x.val)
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
  have Family : WFamilyFormation V H F idx :=
    wFamilyFormation_of_modelOfZF V H F model idx J.indexSet
      (fun i => indexVal i ▸ (J.indexes _).2 ⟨i,rfl⟩)
  obtain ⟨dom,hd,hs⟩ := KYGroundModel.InternalHierarchy.rank_domain_of_modelOfZF
    V H F model κ.ord (indexOrdinal ▸ J.indexSet.property)
  have rankSpec (x : W₀) : WMem x dom ↔ x.val.rank < Order.succ κ.ord :=
    (hs x.val).trans (and_iff_right x.property)
  have he : WMem empty dom := by
    apply (rankSpec empty).2
    rw [emptyVal,ZFSet.rank_empty]
    exact lt_of_le_of_lt zero_le (Order.lt_succ κ.ord)
  obtain ⟨t,hdt,het,htrans⟩ := transitive_bound_of_zf hX hModel dom empty hd he
  exact actual_mathlib_coded_W ht htop ord groundAction hH hnorm groundSep sepGeneric
    J hidx indexVal U empty power omega emptyVal power_spec derived natIdx sourceNat
    targetNat seqApp C Family generic tables L indexOrdinal identityOK fixLift seedValue
    (pairs_of_zf hX hModel) (repl_of_zf hModel)
    (KYGroundModel.SetRecursion.boundedUltrapower_setRecursion X hX hModel)
    (products_of_zf hX hModel) (powers_of_zf hX hModel) t dom het htrans hdt rankSpec

end KYGroundModel.Positive

#print axioms KYGroundModel.Positive.actual_mathlib_coded_ZF
