import SortLogicExpansions
import RankedWFTruth

/-!
Concrete atoms of the source sort language: cross-sort equality,
relation-symbol applications, relation-variable applications, and
function-symbol graph applications. Arguments are internal finite
function tuples, and constants are looked up in the model interpretation
rather than changed by quantifier assignments.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {C : OrderedPairConvention}
variable (I : C.Interpretation M) (hE : Extensional M)

set_predicate SL_lookup_d / sl_lookup_m (J a v z) in M using I :=
  ⟪Formula.satisfies_orderedPairMem_iff(v,z,J) ∨
    Formula.satisfies_orderedPairMem_iff(v,z,a)⟫

set_predicate SL_read_args_d / sl_read_args_m (J a f t) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(t) ∧
    ∀ i z, Formula.satisfies_orderedPairMem_iff(i,z,t) ↔
      ∃ v, Formula.satisfies_orderedPairMem_iff(i,v,f) ∧ SL_lookup_d(J,a,v,z)⟫

theoremₛ sl_lookup_unique_l {J a v z w}
    (hJ : M.IsSetFunction I J) (ha : M.IsSetFunction I a)
    (disj : ∀ v z w, M.PairMember I v z J → ¬ M.PairMember I v w a)
    (hz : SL_lookup_d I J a v z) (hw : SL_lookup_d I J a v w) : z=w := by
  rcases hz with hz|hz <;> rcases hw with hw|hw
  · exact hJ.2 v z w hz hw
  · exact False.elim (disj v z w hz hw)
  · exact False.elim (disj v w z hw hz)
  · exact ha.2 v z w hz hw

/-- A finite argument expression has its actual evaluated value tuple
in the internal model. No choice is used: every argument value is
uniquely specified by the model and assignment. -/
theoremₛ sl_read_args_exists_l (Z : M.Models ZF) {J a n V B f}
    (hJ : M.IsSetFunction I J) (ha : M.IsSetFunction I a)
    (disj : ∀ v z w, M.PairMember I v z J → ¬ M.PairMember I v w a)
    (hf : M.IsSetFunctionFromTo I f n V)
    (total : ∀ v, M.mem v V → ∃ z, M.mem z B ∧ SL_lookup_d I J a v z) :
    ∃ t, M.IsSetFunctionFromTo I t n B ∧ SL_read_args_d I J a f t := by
  obtainₛ (point) t,ht,read := ⟪i∈n ↦ z∈B |
    ∃ v, Formula.satisfies_orderedPairMem_iff(i,v,f) ∧ SL_lookup_d(J,a,v,z)⟫ using I
  case value =>
    intro i hi
    obtain_dep ⟨v,hv,hiv⟩ := hf.2.2 i hi
    obtain_dep ⟨z,hz,hl⟩ := total v hv
    refine ⟨z,hz,⟨v,hiv,hl⟩,?_⟩
    intro w h
    obtain_dep ⟨v',hiv',hw⟩ := h
    have eq := hf.1.2 i v' v hiv' hiv
    subst v'
    exact sl_lookup_unique_l I hJ ha disj hl hw
  refine ⟨t,ht,ht.1,fun i z => (read i z).trans ?_⟩
  constructor
  · intro h
    exact h.2
  · rintro ⟨v,hiv,hvz⟩
    exact ⟨hf.input_mem_of_pairMember hiv,v,hiv,hvz⟩

theoremₛ sl_read_args_unique_l (Z : M.Models ZF) {J a f t t'}
    (ht : SL_read_args_d I J a f t) (ht' : SL_read_args_d I J a f t') : t=t' :=
  ht.1.1.eq_of_pairMember_iff Z.1 ht'.1.1 (fun i z => (ht.2 i z).trans (ht'.2 i z).symm)

/-- Distinct tags for equality, ordinary relation/function-graph
application and relation-variable application. In the function case
the tuple includes the output as final coordinate, as in the source. -/
set_predicate SL_atom_d / sl_atom_m2 (te tr tv J R p a) in M using I :=
  ⟪(∃ x y z, RankedRelationalTruth.BinTag_d(te,p,x,y) ∧ SL_lookup_d(J,a,x,z) ∧
      SL_lookup_d(J,a,y,z)) ∨
    (∃ s f t, RankedRelationalTruth.BinTag_d(tr,p,s,f) ∧ SL_read_args_d(J,a,f,t) ∧
      Formula.satisfies_orderedPairMem_iff(s,t,R)) ∨
    (∃ s f t A, RankedRelationalTruth.BinTag_d(tv,p,s,f) ∧ SL_read_args_d(J,a,f,t) ∧
      Formula.satisfies_orderedPairMem_iff(s,A,a) ∧ t∈A)⟫

theoremₛ sl_equality_atom_l {te tr tv J R p a x y z w}
    (tags : te≠tr ∧ te≠tv)
    (hJ : M.IsSetFunction I J) (ha : M.IsSetFunction I a)
    (disj : ∀ v z w, M.PairMember I v z J → ¬ M.PairMember I v w a)
    (code : RankedRelationalTruth.BinTag_d I te p x y)
    (hz : SL_lookup_d I J a x z) (hw : SL_lookup_d I J a y w) :
    SL_atom_d I te tr tv J R p a ↔ z=w := by
  constructor
  · rintro (⟨x',y',u,hcode,hx,hy⟩|⟨s,f,t,hcode,_,_⟩|⟨s,f,t,A,hcode,_,_,_⟩)
    · obtain ⟨_,rfl,rfl⟩ := RankedRelationalTruth.tagged_injective I hcode code
      exact (sl_lookup_unique_l I hJ ha disj hz hx).trans
        (sl_lookup_unique_l I hJ ha disj hy hw)
    · exact False.elim (tags.1 (RankedRelationalTruth.tagged_injective I code hcode).1)
    · exact False.elim (tags.2 (RankedRelationalTruth.tagged_injective I code hcode).1)
  · rintro rfl
    exact Or.inl ⟨x,y,z,code,hz,hw⟩

theoremₛ sl_relation_atom_l (Z : M.Models ZF) {te tr tv J R p a s f t}
    (tags : tr≠te ∧ tr≠tv) (code : RankedRelationalTruth.BinTag_d I tr p s f)
    (ht : SL_read_args_d I J a f t) :
    SL_atom_d I te tr tv J R p a ↔ M.PairMember I s t R := by
  constructor
  · rintro (⟨x,y,u,hcode,_,_⟩|⟨s',f',t',hcode,ht',hrel⟩|⟨s',f',t',A,hcode,_,_,_⟩)
    · exact False.elim (tags.1 (RankedRelationalTruth.tagged_injective I code hcode).1)
    · obtain ⟨_,rfl,rfl⟩ := RankedRelationalTruth.tagged_injective I hcode code
      exact (sl_read_args_unique_l I Z ht ht').symm ▸ hrel
    · exact False.elim (tags.2 (RankedRelationalTruth.tagged_injective I code hcode).1)
  · intro h
    exact Or.inr (Or.inl ⟨s,f,t,code,ht,h⟩)

theoremₛ sl_variable_atom_l (Z : M.Models ZF) {te tr tv J R p a s f t A}
    (tags : tv≠te ∧ tv≠tr) (code : RankedRelationalTruth.BinTag_d I tv p s f)
    (ha : M.IsSetFunction I a) (hs : M.PairMember I s A a)
    (ht : SL_read_args_d I J a f t) :
    SL_atom_d I te tr tv J R p a ↔ M.mem t A := by
  constructor
  · rintro (⟨x,y,u,hcode,_,_⟩|⟨s',f',t',hcode,_,_⟩|⟨s',f',t',A',hcode,ht',hs',hrel⟩)
    · exact False.elim (tags.1 (RankedRelationalTruth.tagged_injective I code hcode).1)
    · exact False.elim (tags.2 (RankedRelationalTruth.tagged_injective I code hcode).1)
    · obtain ⟨_,rfl,rfl⟩ := RankedRelationalTruth.tagged_injective I hcode code
      have e1 := sl_read_args_unique_l I Z ht ht'
      have e2 := ha.2 _ A A' hs hs'
      exact e1.symm ▸ e2.symm ▸ hrel
  · intro h
    exact Or.inr (Or.inr ⟨s,f,t,A,code,ht,hs,h⟩)

/-- The ordinary atomic truth table is computed from actual graph
interpretations and assignments by native Separation. -/
theoremₛ sl_atom_table_exists_l (Z : M.Models ZF) {te tr tv J R N As}
    : ∃ At, M.IsSetRelation I At ∧ ∀ p a, M.PairMember I p a At ↔
      M.mem p N ∧ M.mem a As ∧ SL_atom_d I te tr tv J R p a := by
  let φ : BinarySchema 5 := {code := closedₛ (sl_atom_m2 (C:=C)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((((⟨fun _ => te,fun _ => te⟩ : Env M 1).push tr).push tv).push J).push R
  have read p a : φ.denote ρ p a ↔ SL_atom_d I te tr tv J R p a := readₛ sl_atom_m2_sat_l I Z.1 ..
  obtain_dep ⟨At,hAt,he⟩ := RankedWFTruth.atom_table_relation_exists I Z φ ρ N As
  exact ⟨At,hAt,fun p a => (he p a).trans (and_congr_right fun _ => and_congr_right fun _ => read p a)⟩

#print axioms sl_read_args_exists_l
#print axioms sl_equality_atom_l
#print axioms sl_relation_atom_l
#print axioms sl_variable_atom_l
#print axioms sl_atom_table_exists_l
end YesMetaZFC.SetTheory.Internal
