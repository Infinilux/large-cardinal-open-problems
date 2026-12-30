import RankedTruth
import YesMetaZFC.SetTheory.Card.FiniteSequenceRecode

/-!
Uniform native satisfaction for internally ranked relation-symbol formula
codes. A relation atom contains a symbol and an actual variable tuple; the
tuple is evaluated by an actual internal composition of functions.
The interpretation is one set of pairs (symbol, value-tuple). Finite arity is
a typing restriction, not a bound built into the semantic engine. This
also handles nullary relations; no fixed vocabulary or standard ω.
-/
namespace RankedRelationalTruth
open YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate BinTag_d / bintag_m (tag p x y) in M using I :=
  ⟪∃ q, OrderedPairConvention.Interpretation.satisfies_code_iff(q,x,y) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p,tag,q)⟫

theorem tagged_injective {t s p x y u v : M.Domain}
    (h : BinTag_d I t p x y) (h' : BinTag_d I s p u v) :
    t=s ∧ x=u ∧ y=v := by
  obtain ⟨q,hq,hp⟩ := h
  obtain ⟨r,hr,hp'⟩ := h'
  obtain ⟨ht,rfl⟩ := I.injective hp hp'
  exact ⟨ht,I.injective hq hr⟩

set_predicate AtomEval_d / atomeval_m (te tr R p a) in M using I :=
  ⟪(∃ x y u, BinTag_d(te,p,x,y) ∧
      Formula.satisfies_orderedPairMem_iff(x,u,a) ∧
      Formula.satisfies_orderedPairMem_iff(y,u,a)) ∨
    (∃ s f g, BinTag_d(tr,p,s,f) ∧ fseq_recode_sat_l(a,f,g) ∧
      Formula.satisfies_orderedPairMem_iff(s,g,R))⟫

/-- The value-tuple of an arbitrary relation application is an actual
function graph of the correct arity. The atomic relation is true exactly
when that actual value-tuple is in the symbol's interpretation. -/
theorem relation_atom_value (Z : M.Models ZF)
    {te tr R p a σ f n V X : M.Domain} (tags : te ≠ tr)
    (code : BinTag_d I tr p σ f)
    (args : M.IsSetFunctionFromTo I f n V)
    (assign : M.IsSetFunctionFromTo I a V X) :
    ∃ g, M.IsSetFunctionFromTo I g n X ∧
      Fseq_recode_d I a f g ∧
      (AtomEval_d I te tr R p a ↔ M.PairMember I σ g R) := by
  obtain ⟨g,hg,recode⟩ := ZF.fseq_compose_l I Z assign args
  refine ⟨g,hg,recode,?_⟩
  constructor
  · rintro (⟨x,y,u,hcode,_,_⟩|⟨s',f',g',hcode,hr,hrel⟩)
    · exact (tags (tagged_injective I hcode code).1).elim
    · obtain ⟨_,rfl,rfl⟩ := tagged_injective I hcode code
      exact (recode.unique_l I Z.1 hr).symm ▸ hrel
  · intro h
    exact Or.inr ⟨σ,f,g,code,recode,h⟩

/-- Equality is the actual equality of the values supplied by the
assignment, and cannot be confused with a relation symbol. -/
theorem equality_atom_value {te tr R p a x y V X u v : M.Domain}
    (tags : te ≠ tr)
    (code : BinTag_d I te p x y)
    (assign : M.IsSetFunctionFromTo I a V X)
    (hu : M.PairMember I x u a) (hv : M.PairMember I y v a) :
    AtomEval_d I te tr R p a ↔ u=v := by
  constructor
  · rintro (⟨x',y',w,hcode,hx,hy⟩|⟨s,f,g,hcode,_,_⟩)
    · obtain ⟨_,rfl,rfl⟩ := tagged_injective I hcode code
      exact (assign.1.2 _ u w hu hx).trans (assign.1.2 _ w v hy hv)
    · exact (tags (tagged_injective I code hcode).1).elim
  · rintro rfl
    exact Or.inl ⟨x,y,u,code,hu,hv⟩

set_predicate AtomTable_d / atomtable_m (te tr R N As At) in M using I :=
  ⟪Formula.satisfies_isRelation_iff(At) ∧
    ∀ p a, Formula.satisfies_orderedPairMem_iff(p,a,At) ↔
      p∈N ∧ a∈As ∧ AtomEval_d(te,tr,R,p,a)⟫

theorem atomtable_exists (Z : M.Models ZF) {te tr R N As : M.Domain} :
    ∃ At, AtomTable_d I te tr R N As At := by
  let φ : BinarySchema 3 := {code := closedₛ (atomeval_m (𝒞 := 𝒞) (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest)}
  let ρ : Env M 3 := ⟨Fin.cases te (Fin.cases tr (fun _ => R)),fun _ => R⟩
  have sat p a : φ.denote ρ p a ↔ AtomEval_d I te tr R p a := readₛ atomeval_sat_l I ..
  obtain ⟨At,hAt,hev⟩ := RankedTruth.atom_table_relation_exists I Z φ ρ N As
  exact ⟨At,hAt,fun p a => (hev p a).trans (and_congr_right fun _ => and_congr_right fun _ => sat p a)⟩

theorem atomtable_unique (Z : M.Models ZF) {te tr R N As At At' : M.Domain}
    (h : AtomTable_d I te tr R N As At) (h' : AtomTable_d I te tr R N As At') : At = At' :=
  h.1.eq_of_pairMember_iff Z.1 h'.1 (fun p a => (h.2 p a).trans (h'.2 p a).symm)

/-- A single object-language definable satisfaction relation (not a host
recursion over a standard formula type), using ZF recursion witnesses. -/
set_predicate Sat_d / sat_m (te tr R N As Neg Con Ex Q p a) in M using I :=
  ⟪p∈N ∧ a∈As ∧ ∃ At T, AtomTable_d(te,tr,R,N,As,At) ∧
    RankedTruth.Truth_d(N,At,As,T,Neg,Con,Ex,Q) ∧ Formula.satisfies_orderedPairMem_iff(p,a,T)⟫

theorem sat_table_read (Z : M.Models ZF)
    {te tr R N As K rk Neg Con Ex Q p a At T : M.Domain}
    (hK : M.IsOrdinal K) (hSyn : RankedTruth.Syntax_d I N K rk Neg Con Ex)
    (hAt : AtomTable_d I te tr R N As At)
    (hT : RankedTruth.Truth_d I N At As T Neg Con Ex Q)
    (hp : M.mem p N) (ha : M.mem a As) :
    Sat_d I te tr R N As Neg Con Ex Q p a ↔ M.PairMember I p a T := by
  constructor
  · rintro ⟨_,_,At',T',ha',ht',hn⟩
    have eq := atomtable_unique I Z ha' hAt
    subst At'
    exact (RankedTruth.truth_agree I Z hK hSyn ht' hT p hp a ha).mp hn
  · intro h; exact ⟨hp,ha,At,T,hAt,hT,h⟩

/-- All formulas and assignments are interpreted by an actual internal Tarski
table at arbitrary rank. Consequently Sat_d is total and uniform wherever
the internal syntax is rank-certified. -/
theorem relational_sat_exists (Z : M.Models ZF)
    {te tr R N As K rk Neg Con Ex Q : M.Domain}
    (hK : M.IsOrdinal K) (hSyn : RankedTruth.Syntax_d I N K rk Neg Con Ex) :
    ∃ At T, AtomTable_d I te tr R N As At ∧ RankedTruth.Truth_d I N At As T Neg Con Ex Q ∧
      ∀ p, M.mem p N → ∀ a, M.mem a As →
        (Sat_d I te tr R N As Neg Con Ex Q p a ↔ M.PairMember I p a T) := by
  obtain ⟨At,hAt⟩ := atomtable_exists I Z
  obtain ⟨T,hT⟩ := RankedTruth.truth_exists I Z hK hSyn
  exact ⟨At,T,hAt,hT,fun p hp a ha => sat_table_read I Z hK hSyn hAt hT hp ha⟩

#print axioms relation_atom_value
#print axioms atomtable_exists
#print axioms relational_sat_exists
end RankedRelationalTruth
