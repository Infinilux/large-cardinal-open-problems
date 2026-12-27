import KYPriorTailSlice

/-! Uniform pure membership query for the unique transformed literal code.
The existential witness is a prior-owned local recursion certificate. -/
namespace KYGroundModel.PriorTailSlice
open KYForcingNames GroundDischarge GroundHS GroundOrbit GroundRank
open KaragilaYuan.InternalLos
open scoped Classical

universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def valueAt {n} (L a s : Fin n) : Formula n :=
  .ex (.ex ((leastTransAt a.succ.succ 1).and
    ((tableAt L.succ.succ 1 0).and (pairMemAt 0 a.succ.succ s.succ.succ))))

def Value (L a s : T) : Prop :=
  ∃ D G : T, rootExact C a D ∧ Table L.val D.val G.val ∧ ZFSet.pair a.val s.val ∈ G.val

include M in
theorem realize_valueAt {n} (L a s : Fin n) (e : Fin n → T) :
    realize GroundMem (valueAt L a s) e ↔ Value C (e L) (e a) (e s) := by
  simp only [valueAt,Value,realize,realize_leastTransAt C,realize_tableAt C M,realize_pairMemAt C M]
  rfl

theorem value_unique {L a s t : T} (hs : Value C L a s) (ht : Value C L a t) : s=t := by
  obtain ⟨D,G,hD,hG,hs⟩ := hs
  obtain ⟨E,J,hE,hJ,ht⟩ := ht
  exact Subtype.ext (tables_agree hD.2.1 hE.2.1 hG hJ a.val s.val t.val hs ht)

include M in
theorem exists_unique_value (L a : T) (hL : Functional L.val) :
    ∃! s : T, Value C L a s := by
  obtain ⟨D,G,hD,hG⟩ := exists_table C M L a hL
  obtain ⟨s,hs⟩ := hG.total a.val hD.1
  let s' : T := ⟨s,(pair_components_ground C G.property hs).2⟩
  exact ⟨s',⟨D,G,hD,hG,hs⟩,fun _ h => value_unique C h ⟨D,G,hD,hG,hs⟩⟩

variable {Q R : Type u} (enc : Q → ZFSet.{u}) (inj : Function.Injective enc)
  (split : Q → P × R) (H : Set R)

theorem value_decode (D₀ : RootCoding C) {L a s : T}
    (hL : ∀ q p, ZFSet.pair (enc q) p ∈ L.val ↔ (split q).2 ∈ H ∧ p = C.condCode (split q).1)
    {x : Name Q} (ha : CanonicalDecoder.decode enc inj a.val = some x) (hs : Value C L a s) :
    C.decode s.val = some (conditional split H x) := by
  obtain ⟨D,G,hD,hG,hs⟩ := hs
  exact decode_from_table C enc inj split H D₀ hL hD.2.1 hG hD.1 hs ha

#print axioms realize_valueAt
#print axioms exists_unique_value
#print axioms value_decode
end KYGroundModel.PriorTailSlice

