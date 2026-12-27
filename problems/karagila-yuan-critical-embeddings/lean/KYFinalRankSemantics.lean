
import MembershipTailFormula
import KYRankGraph

/-! Actual ZF-set semantics for the membership formulas in the final
Karagila–Yuan obstruction. Transitivity, not closure under arbitrary
pairing, suffices for bounded graph-value absoluteness. -/
namespace KYFinalRank

open FirstOrder
open scoped FirstOrder

universe u

def memLanguage : FirstOrder.Language where
  Functions _ := Empty
  Relations n := PLift (n=2)

def memRel : memLanguage.Relations 2 := PLift.up rfl

def TransitivePart (X : Set ZFSet.{u}) : Prop :=
  ∀ ⦃a b : ZFSet.{u}⦄, a ∈ b → b ∈ X → a ∈ X

instance partStructure (X : Set ZFSet.{u}) : memLanguage.Structure X where
  funMap f := Empty.elim f
  RelMap {n} r := by
    have h := r.down
    subst n
    exact fun x => (x 0).val ∈ (x 1).val

def PartMem {X : Set ZFSet.{u}} (a b : X) : Prop := a.val ∈ b.val

@[simp] theorem relMap_mem {X : Set ZFSet.{u}} (a b : X) :
    Language.Structure.RelMap memRel ![a,b] ↔ PartMem a b := Iff.rfl

def rankPart (W : Set ZFSet.{u}) (κ : Ordinal.{u}) : Set ZFSet.{u} :=
  {x | x ∈ W ∧ x.rank ≤ κ}

theorem rankPart_trans {W : Set ZFSet.{u}} {κ : Ordinal.{u}} (hW : TransitivePart W) :
    TransitivePart (rankPart W κ) := by
  intro a b h hb
  exact ⟨hW h hb.1,(ZFSet.rank_lt_of_mem h).le.trans hb.2⟩

theorem part_unordered_iff {X : Set ZFSet.{u}} (hX : TransitivePart X)
    (s x y : X) : KYTailTransfer.IsPair PartMem s x y ↔ s.val = ({x.val,y.val} : ZFSet.{u}) := by
  constructor
  · intro hh
    apply ZFSet.ext
    intro z
    simp only [ZFSet.mem_pair]
    constructor
    · intro hz
      exact ((hh ⟨z,hX hz s.property⟩).mp hz).imp
        (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl|rfl)
      · exact (hh x).mpr (Or.inl rfl)
      · exact (hh y).mpr (Or.inr rfl)
  · intro hh z
    change z.val ∈ s.val ↔ _
    rw [hh,ZFSet.mem_pair]
    exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm

theorem part_kuratowski_iff {X : Set ZFSet.{u}} (hX : TransitivePart X)
    (p i v : X) : KYTailTransfer.IsKuratowski PartMem p i v ↔ p.val = ZFSet.pair i.val v.val := by
  constructor
  · rintro ⟨s,t,hs,ht,hp⟩
    rw [(part_unordered_iff hX p s t).mp hp,
      (part_unordered_iff hX s i i).mp hs,
      (part_unordered_iff hX t i v).mp ht]
    simp [ZFSet.pair]
  · intro he
    have hs : ({i.val} : ZFSet.{u}) ∈ p.val := by rw [he]; exact ZFSet.mem_pair.mpr (Or.inl rfl)
    have ht : ({i.val,v.val} : ZFSet.{u}) ∈ p.val := by rw [he]; exact ZFSet.mem_pair.mpr (Or.inr rfl)
    let s : X := ⟨{i.val},hX hs p.property⟩
    let t : X := ⟨{i.val,v.val},hX ht p.property⟩
    exact ⟨s,t,(part_unordered_iff hX _ _ _).mpr (by simp [s]),
      (part_unordered_iff hX _ _ _).mpr rfl,(part_unordered_iff hX _ _ _).mpr he⟩

theorem part_graphValue_iff {X : Set ZFSet.{u}} (hX : TransitivePart X)
    (f i v : X) : KYTailTransfer.GraphValue PartMem f i v ↔ ZFSet.pair i.val v.val ∈ f.val := by
  constructor
  · rintro ⟨p,hp,he⟩
    exact (part_kuratowski_iff hX _ _ _).mp he ▸ hp
  · intro h
    exact ⟨⟨_,hX h f.property⟩,h,(part_kuratowski_iff hX _ _ _).mpr rfl⟩

theorem pairCoordinates_mem {X : Set ZFSet.{u}} (hX : TransitivePart X)
    {f i v : ZFSet.{u}} (hf : f∈X) (h : ZFSet.pair i v ∈ f) : i∈X ∧ v∈X := by
  have hp : ZFSet.pair i v ∈ X := hX h hf
  have hin : ({i,v} : ZFSet.{u}) ∈ ZFSet.pair i v := ZFSet.mem_pair.mpr (Or.inr rfl)
  exact ⟨hX (ZFSet.mem_pair.mpr (Or.inl rfl)) (hX hin hp),
    hX (ZFSet.mem_pair.mpr (Or.inr rfl)) (hX hin hp)⟩

variable {α : Type*}

@[simp] theorem realiza_mem {X : Set ZFSet.{u}} (a b : memLanguage.Term α) (v : α → X) :
    (memRel.formula₂ a b).Realize v ↔ (a.realize v).val ∈ (b.realize v).val := by
  rw [Language.Formula.realize_rel₂,relMap_mem]
  exact Iff.rfl

theorem realiza_pair {X : Set ZFSet.{u}} (hX : TransitivePart X)
    (p i y : memLanguage.Term α) (v : α → X) :
    (KYTailTransfer.kuratowski memRel p i y).Realize v ↔
      (p.realize v).val = ZFSet.pair (i.realize v).val (y.realize v).val := by
  rw [KYTailTransfer.realize_kuratowski]
  change KYTailTransfer.IsKuratowski PartMem _ _ _ ↔ _
  exact part_kuratowski_iff hX _ _ _

theorem realiza_graph {X : Set ZFSet.{u}} (hX : TransitivePart X)
    (f i y : memLanguage.Term α) (v : α → X) :
    (KYTailTransfer.graphValue memRel f i y).Realize v ↔
      ZFSet.pair (i.realize v).val (y.realize v).val ∈ (f.realize v).val := by
  rw [KYTailTransfer.realize_graphValue]
  change KYTailTransfer.GraphValue PartMem _ _ _ ↔ _
  exact part_graphValue_iff hX _ _ _

#print axioms KYFinalRank.part_graphValue_iff
#print axioms KYFinalRank.rankPart_trans
end KYFinalRank

