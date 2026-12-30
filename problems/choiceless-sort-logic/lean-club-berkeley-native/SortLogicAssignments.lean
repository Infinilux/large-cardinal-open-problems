import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-!
A native ZF set of partial, typed assignments. The permission relation
records the legal values of each variable (individual or relation).
No choice of a value at every variable is needed; the empty
assignment is included. Quantification changes precisely one entry.
These are ingredients for typed higher-order and sort-logic semantics.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {C : OrderedPairConvention}
variable (I : C.Interpretation M)
variable (hE : Extensional M)

set_predicate SL_typed_assignment_d / sl_typed_assignment_m (P a) in M using I, hE :=
  ⟪Formula.satisfies_isFunction_iff(a) ∧ a ⊆ P⟫

set_predicate SL_update_d / sl_update_m (P a b v) in M using I, hE :=
  ⟪SL_typed_assignment_d(P,a) ∧ SL_typed_assignment_d(P,b) ∧
    ∃ z, Formula.satisfies_orderedPairMem_iff(v,z,P) ∧
      ∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,b) ↔
        ((Formula.satisfies_extensionalEq_iff_eq(x,v) ∧ Formula.satisfies_extensionalEq_iff_eq(y,z)) ∨
         (¬ Formula.satisfies_extensionalEq_iff_eq(x,v) ∧ Formula.satisfies_orderedPairMem_iff(x,y,a)))⟫

theoremₛ sl_assignments_exists (Z : M.Models ZF) (P : M.Domain) :
    ∃ As, ∀ a, M.mem a As ↔ SL_typed_assignment_d I P a := by
  obtainₛ D,hD := ⟪𝒫(P)⟫
  obtainₛ As,hAs := ⟪a ∈ D | SL_typed_assignment_d(P,a)⟫ using I
  refine ⟨As,fun a => (hAs a).trans ?_⟩
  exact ⟨And.right,fun h => ⟨(hD a).mpr h.2,h⟩⟩

theoremₛ sl_update_exists (Z : M.Models ZF) {P a v z : M.Domain}
    (hP : M.IsSetRelation I P) (ha : SL_typed_assignment_d I P a)
    (hv : M.PairMember I v z P) :
    ∃ b, SL_typed_assignment_d I P b ∧
      ∀ x y, M.PairMember I x y b ↔ (x=v ∧ y=z) ∨ (x≠v ∧ M.PairMember I x y a) := by
  obtainₛ b,hb := ⟪q ∈ P | ∃ x y, OrderedPairConvention.Interpretation.satisfies_code_iff(q,x,y) ∧
    ((x = v ∧ y = z) ∨ (x ≠ v ∧ q ∈ a))⟫ using I
  have read (x y : M.Domain) : M.PairMember I x y b ↔
      (x=v ∧ y=z) ∨ (x≠v ∧ M.PairMember I x y a) := by
    constructor
    · rintro ⟨q,hq,hqb⟩
      obtain_dep ⟨_,x',y',hq',he⟩ := (hb q).mp hqb
      obtain ⟨ex,ey⟩ := I.injective hq hq'
      rw [← ex,← ey] at he
      exact he.elim Or.inl (fun ⟨hx,hqa⟩ => Or.inr ⟨hx,q,hq,hqa⟩)
    · rintro (⟨rfl,rfl⟩|⟨hne,q,hq,hqa⟩)
      · obtain_dep ⟨q,hq,hqP⟩ := hv
        exact ⟨q,hq,(hb q).mpr ⟨hqP,_,_,hq,Or.inl ⟨rfl,rfl⟩⟩⟩
      · exact ⟨q,hq,(hb q).mpr ⟨ha.2 q hqa,x,y,hq,Or.inr ⟨hne,hqa⟩⟩⟩
  have sub : M.MemberSubset b P := fun q hq => ((hb q).mp hq).1
  have funb : M.IsSetFunction I b := by
    refine ⟨fun q hq => hP q (sub q hq),fun x y y' hy hy' => ?_⟩
    rcases (read x y).mp hy with ⟨hx,hy⟩|⟨hx,hy⟩ <;>
      rcases (read x y').mp hy' with ⟨hx',hy'⟩|⟨hx',hy'⟩
    · exact hy.trans hy'.symm
    · exact False.elim (hx' hx)
    · exact False.elim (hx hx')
    · exact ha.1.2 x y y' hy hy'
  exact ⟨b,⟨funb,sub⟩,read⟩

/-- Updating a variable to a specified permitted value produces a
unique actual graph, independent of how the set was constructed. -/
theoremₛ sl_update_unique (Z : M.Models ZF) {P a b c v z : M.Domain}
    (hb : SL_typed_assignment_d I P b)
    (hc : SL_typed_assignment_d I P c)
    (readb : ∀ x y, M.PairMember I x y b ↔ (x=v ∧ y=z) ∨ (x≠v ∧ M.PairMember I x y a))
    (readc : ∀ x y, M.PairMember I x y c ↔ (x=v ∧ y=z) ∨ (x≠v ∧ M.PairMember I x y a)) : b=c :=
  hb.1.1.eq_of_pairMember_iff Z.1 hc.1.1 (fun x y => (readb x y).trans (readc x y).symm)

theoremₛ sl_quantifier_access (Z : M.Models ZF) {P As a v z : M.Domain}
    (hP : M.IsSetRelation I P)
    (hAs : ∀ a, M.mem a As ↔ SL_typed_assignment_d I P a)
    (ha : M.mem a As) (hz : M.PairMember I v z P) :
    ∃ b, M.mem b As ∧ SL_update_d I P a b v ∧ M.PairMember I v z b := by
  obtain_dep ⟨b,hb,read⟩ := sl_update_exists I Z hP ((hAs a).mp ha) hz
  exact ⟨b,(hAs b).mpr hb,⟨(hAs a).mp ha,hb,z,hz,read⟩,(read v z).mpr (Or.inl ⟨rfl,rfl⟩)⟩

/-- For each variable-reading node, the assignment relation is a
genuine subset of (Node × As) × As, rather than a postulated
quantifier-preservation predicate. -/
set_predicate SL_qentry_d / sl_qentry_m (P As Vmap q) in M using I, hE :=
  ⟪∃ w a b, a ∈ As ∧ b ∈ As ∧ ∃ z, OrderedPairConvention.Interpretation.satisfies_code_iff(q,z,b) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(z,w,a) ∧
    ∃ v, Formula.satisfies_orderedPairMem_iff(w,v,Vmap) ∧ SL_update_d(P,a,b,v)⟫

theoremₛ sl_quantifier_table (Z : M.Models ZF) {P N As Vmap : M.Domain} :
    ∃ Q, ∀ w a b, M.mem w N → M.mem a As → M.mem b As →
      ((∃ z, I.Codes z w a ∧ M.PairMember I z b Q) ↔
        ∃ v, M.PairMember I w v Vmap ∧ SL_update_d I P a b v) := by
  obtainₛ NA,hNA := ⟪N × As⟫ using I
  obtainₛ Q0,hQ0 := ⟪NA × As⟫ using I
  obtainₛ Q,hQ := ⟪q ∈ Q0 | SL_qentry_d(P,As,Vmap,q)⟫ using I
  refine ⟨Q,fun w a b hw ha hb => ?_⟩
  constructor
  · rintro ⟨z,hz,t,ht,htQ⟩
    obtain_dep ⟨_,w',a',b',_,_,z',ht',hz',v,hv,hu⟩ := (hQ t).mp htQ
    obtain ⟨he,hb'⟩ := I.injective ht ht'
    obtain ⟨hw',ha'⟩ := I.injective (he ▸ hz) hz'
    rw [← hw'] at hv
    rw [← ha',← hb'] at hu
    exact ⟨v,hv,hu⟩
  · rintro ⟨v,hv,hu⟩
    obtain_dep ⟨z,hz⟩ := I.total w a
    obtain_dep ⟨t,ht⟩ := I.total z b
    have hzNA := (hNA z).mpr ⟨w,hw,a,ha,hz⟩
    have htQ := (hQ0 t).mpr ⟨z,hzNA,b,hb,ht⟩
    exact ⟨z,hz,t,ht,(hQ t).mpr ⟨htQ,w,a,b,ha,hb,z,ht,hz,v,hv,hu⟩⟩

#print axioms sl_assignments_exists
#print axioms sl_quantifier_access
#print axioms sl_quantifier_table
end YesMetaZFC.SetTheory.Internal
