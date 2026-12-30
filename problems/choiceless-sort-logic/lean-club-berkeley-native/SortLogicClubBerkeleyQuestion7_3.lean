import SortLogicUnionSourceCoding
import SortLogicClubBerkeleyUnionReverse

/-! Osinski, *Compactness beyond choice and HOD*, Question 7.3.
The endpoint uses the entire many-sorted carrier for relation type,
actual increasing sequence functions with the exact theory union, and
actual set-coded fixed-level sort satisfaction. The normalized syntax
also admits formulas outside the author's particular presentation;
all source primitives are covered, and the reverse uses only ordinary
infinitary closed sentences of the source sublogic. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

theoremₛ sl_union_source_compact_iff_berkeley_l (B : SLSourceCodes M) (k : Nat) {ω lam}
    (hω : M.IsOmega ω) (reg : M.IsRegularCardinal I lam) :
    CbBerkeley Z ω lam ↔ SLUnionSourceCompact Z B k ω lam := by
  constructor
  · exact sl_union_source_compact_of_berkeley_l Z B k hω
  · intro compact
    have hm := sl_source_codes_mem_l Z B hω
    have hne : B.zero≠B.one := fun e => (by decide : (0:Nat)≠1)
      (num_injective_l (ZF.modelsKP Z) B.n0 (e.symm ▸ B.n1))
    exact sl_club_berkeley_union_reverse_l Z k hω reg B.n0 hm.1 hm.2.2.1 hne
      (sl_source_codes_two_l Z B) (sl_source_codes_distinct_l Z B) hm.1 hm.2.2.2.1
      compact

/-- **Question 7.3**, all relation types on the entire carrier, all
vocabularies and actual increasing sequences, at each fixed finite
sort level. Ambient ZF is the only set-theoretic background theory. -/
theoremₛ question7_3_full_carrier (k : Nat) {ω lam}
    (hω : M.IsOmega ω) (reg : M.IsRegularCardinal I lam) :
    CbBerkeley Z ω lam ↔ SLUnionExactFixedLevelCompact Z k ω lam := by
  constructor
  · intro cb
    obtain ⟨B⟩ := sl_source_codes_exists_l Z
    exact ⟨B,(sl_union_exact_source_compact_iff_l Z B k hω).mp
      ((sl_union_source_compact_iff_berkeley_l Z B k hω reg).mp cb)⟩
  · rintro ⟨B,compact⟩
    exact (sl_union_source_compact_iff_berkeley_l Z B k hω reg).mpr
      ((sl_union_exact_source_compact_iff_l Z B k hω).mpr compact)

#print axioms question7_3_full_carrier
end YesMetaZFC.SetTheory.Internal
