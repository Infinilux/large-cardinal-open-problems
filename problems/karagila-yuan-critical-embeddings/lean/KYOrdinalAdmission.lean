import KYGroundModel
import Mathlib.SetTheory.ZFC.Ordinal

/-! An ordinal in the evaluated symmetric model is a ground ordinal.
The direct bound is the rank of its actual ground code, not an assumption
that the ambient forcing-name rank function is already in the ground. -/
namespace KYGroundModel

open KYForcingNames
universe u v
variable {P : Type u}

/-- The valuation rank never exceeds the rank of the actual Kuratowski
code. The decoder's root-entry equation yields a strict rank drop to a
child code across three membership edges. -/
theorem val_rank_le_groundCode (C : CodedGround P) (F : Set P)
    {code : ZFSet.{u}} {n : Name P} (hd : C.decode code = some n) :
    (Name.val F n).rank ≤ code.rank := by
  induction n using Name.child_wf.induction generalizing code with
  | h n ih =>
    apply ZFSet.rank_le_iff.2
    intro a h
    obtain ⟨p,_,y,hy,rfl⟩ := (Name.mem_val_iff F n a).1 h
    obtain ⟨b,hpair,hyb⟩ := (C.decode_entries hd p y).1 hy
    have hinner : ({C.condCode p,b} : ZFSet.{u}) ∈ ZFSet.pair (C.condCode p) b :=
      ZFSet.mem_pair.2 (Or.inr rfl)
    have hb : b ∈ ({C.condCode p,b} : ZFSet.{u}) := ZFSet.mem_pair.2 (Or.inr rfl)
    exact (ih y ⟨p,hy⟩ hyb).trans_lt
      ((ZFSet.rank_lt_of_mem hb).trans
        ((ZFSet.rank_lt_of_mem hinner).trans (ZFSet.rank_lt_of_mem hpair)))

variable {G : Type v} [Group G] [MulAction G P]

/-- Only ordinals of the actual W are shown to be in the ground. The
scope of the remaining ordinary ground rank-closure input is just the
ranks of its own sets. -/
theorem ordinal_in_ground (C : CodedGround P)
    (rankGround : ∀ c ∈ C.ground, c.rank.toZFSet ∈ C.ground)
    (S : Set (Subgroup G)) (F : Set P) (a : ZFSet.{u})
    (ha : InW C.arena S F a) (haOrd : a.IsOrdinal) : a ∈ C.ground := by
  obtain ⟨n, ⟨c,hc,hdecode⟩, _, rfl⟩ := ha
  have hr := val_rank_le_groundCode C F hdecode
  have hcO := rankGround c hc
  rcases lt_or_eq_of_le hr with hlt | he
  · exact C.transitive (haOrd.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hlt) hcO
  · have he' := congrArg Ordinal.toZFSet he
    rw [haOrd.toZFSet_rank_eq] at he'
    rwa [he']

theorem admit_check_of_W_ordinal (C : CodedGround P) (top : P)
    (rankGround : ∀ c ∈ C.ground, c.rank.toZFSet ∈ C.ground)
    (checkGround : ∀ a ∈ C.ground, C.arena.admits (Name.check top a))
    (S : Set (Subgroup G)) (F : Set P) (a : ZFSet.{u})
    (ha : InW C.arena S F a) (haOrd : a.IsOrdinal) :
    C.arena.admits (Name.check top a) :=
  checkGround a (ordinal_in_ground C rankGround S F a ha haOrd)

#print axioms val_rank_le_groundCode
#print axioms admit_check_of_W_ordinal

end KYGroundModel
