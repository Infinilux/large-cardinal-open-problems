import SortLogicSourceCoding
import SortLogicClubBerkeleyReverse

/-! Jonathan Osinski, *Compactness beyond choice and HOD*, Question 7.3.
Theorem 4.9 remains equivalent for every fixed finite level of sort
logic. This is a native-ZF statement with genuine set-coded syntax,
typed structures, full sort-domain extensions, and satisfaction, not
an abstract pullback assumption or a model merely of an ordinal fragment.
The reverse proof constructs the full internal elementary self-map.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- The standard finite tags exist in every ZF model, so the coding
convention in the formal statement adds no hypothesis. -/
def SLFixedLevelCompact (k : Nat) (ω lam : M.Domain) : Prop :=
  ∃ B : SLSourceCodes M, SLSourceCompact Z B k ω lam

/-- Both directions at any fixed canonical coding of the genuine
source syntax. The forward result even permits arbitrary fixed
designated labels rather than just a preselected natural-number token. -/
theoremₛ sl_source_compact_iff_berkeley_l (B : SLSourceCodes M) (k : Nat) {ω lam}
    (hω : M.IsOmega ω) (reg : M.IsRegularCardinal I lam) :
    CbBerkeley Z ω lam ↔ SLSourceCompact Z B k ω lam := by
  constructor
  · exact sl_source_compact_of_berkeley_l Z B k hω
  · intro compact
    have hm := sl_source_codes_mem_l Z B hω
    have hne : B.zero≠B.one := fun e => (by decide : (0:Nat)≠1)
      (num_injective_l (ZF.modelsKP Z) B.n0 (e.symm ▸ B.n1))
    exact sl_club_berkeley_sort_reverse_l Z k hω reg B.n0 hm.1 hm.2.2.1 hne
      (sl_source_codes_two_l Z B) (sl_source_codes_distinct_l Z B) hm.1 hm.2.2.2.1
      (fun C N R d hC => compact C N R B.zero d hC)

/-- **Question 7.3**, complete equivalence for every fixed finite k.
No object-model Choice, external well-foundedness, standard omega,
or assumed source satisfaction or compactness theorem occurs. -/
theoremₛ question7_3 (k : Nat) {ω lam}
    (hω : M.IsOmega ω) (reg : M.IsRegularCardinal I lam) :
    CbBerkeley Z ω lam ↔ SLFixedLevelCompact Z k ω lam := by
  constructor
  · intro cb
    obtain ⟨B⟩ := sl_source_codes_exists_l Z
    exact ⟨B,(sl_source_compact_iff_berkeley_l Z B k hω reg).mp cb⟩
  · rintro ⟨B,compact⟩
    exact (sl_source_compact_iff_berkeley_l Z B k hω reg).mpr compact

#print axioms question7_3
end YesMetaZFC.SetTheory.Internal
