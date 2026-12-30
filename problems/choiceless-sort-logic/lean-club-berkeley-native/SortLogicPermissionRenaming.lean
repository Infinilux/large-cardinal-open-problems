import SortLogicTypedModels
import SortLogicAssignmentRenaming
import SortLogicAtomSemantics

/-!
The legal-value and atomic argument maps are invariant under the
actual bijections of variable names. Sort labels (and finite
configurations of them) stay fixed. Individual values and relation
tuples are not changed by this relabeling.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {C : OrderedPairConvention}
variable (I : C.Interpretation M)

theoremₛ sl_value_rename_l {D Vind Vind' Vrel Vrel' v v' z}
    (ind : ∀ s, M.PairMember I v s Vind ↔ M.PairMember I v' s Vind')
    (rel : ∀ c, M.PairMember I v c Vrel ↔ M.PairMember I v' c Vrel') :
    SL_value_d I D Vind Vrel v z ↔ SL_value_d I D Vind' Vrel' v' z := by
  constructor
  · rintro (⟨s,B,hvs,hsB,hz⟩|⟨c,hvc,hz⟩)
    · exact Or.inl ⟨s,B,(ind s).mp hvs,hsB,hz⟩
    · exact Or.inr ⟨c,(rel c).mp hvc,hz⟩
  · rintro (⟨s,B,hvs,hsB,hz⟩|⟨c,hvc,hz⟩)
    · exact Or.inl ⟨s,B,(ind s).mpr hvs,hsB,hz⟩
    · exact Or.inr ⟨c,(rel c).mpr hvc,hz⟩

/-- No coherence is demanded of the new tuple values: the original
value tuple is exactly the tuple read after renaming all its variable
or constant symbols. -/
theoremₛ sl_read_args_renamed_l {J J' a a' f f' t F}
    (lookup : ∀ v v' z, M.PairMember I v v' F →
      (SL_lookup_d I J a v z ↔ SL_lookup_d I J' a' v' z))
    (argF : ∀ i v, M.PairMember I i v f → ∃ v', M.PairMember I i v' f' ∧ M.PairMember I v v' F)
    (argB : ∀ i v', M.PairMember I i v' f' → ∃ v, M.PairMember I i v f ∧ M.PairMember I v v' F) :
    SL_read_args_d I J a f t ↔ SL_read_args_d I J' a' f' t := by
  have het i z : (∃ v, M.PairMember I i v f ∧ SL_lookup_d I J a v z) ↔
      (∃ v', M.PairMember I i v' f' ∧ SL_lookup_d I J' a' v' z) := by
    constructor
    · rintro ⟨v,hv,hz⟩
      obtain ⟨v',hv',hF⟩ := argF i v hv
      exact ⟨v',hv',(lookup v v' z hF).mp hz⟩
    · rintro ⟨v',hv',hz⟩
      obtain ⟨v,hv,hF⟩ := argB i v' hv'
      exact ⟨v,hv,(lookup v v' z hF).mpr hz⟩
  exact ⟨fun h => ⟨h.1,fun i z => (h.2 i z).trans (het i z)⟩,
    fun h => ⟨h.1,fun i z => (h.2 i z).trans (het i z).symm⟩⟩

theoremₛ sl_lookup_rename_l {J J' a a' F v v' z}
    (inj : M.IsSetInjective I F)
    (cst : ∀ v v' z, M.PairMember I v v' F →
      (M.PairMember I v z J ↔ M.PairMember I v' z J'))
    (ra : SL_reindex_d I F a a') (hv : M.PairMember I v v' F) :
    SL_lookup_d I J a v z ↔ SL_lookup_d I J' a' v' z :=
  or_congr (cst v v' z hv) (sl_reindex_exact_l I inj ra hv)

#print axioms sl_value_rename_l
#print axioms sl_read_args_renamed_l
#print axioms sl_lookup_rename_l
end YesMetaZFC.SetTheory.Internal
