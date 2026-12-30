import SortLogicTypedModels

/-!
Native expansions by new sorts. Existing sort domains are preserved
as actual sets (not merely up to isomorphism); the new domains can be
arbitrary nonempty sets and may overlap old domains. Ordinary
vocabulary interpretations are unchanged in a sort expansion.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {C : OrderedPairConvention}
variable (I : C.Interpretation M) (hE : Extensional M)

set_predicate SL_domain_expand_d / sl_domain_expand_m (D New D') in M using I, hE :=
  ⟪Formula.satisfies_isFunction_iff(D) ∧ Formula.satisfies_isFunction_iff(D') ∧ D⊆D' ∧
    (∀ s∈New, (¬ ∃ B, Formula.satisfies_orderedPairMem_iff(s,B,D)) ∧
      ∃ B, Formula.satisfies_orderedPairMem_iff(s,B,D') ∧ ∃ x, x∈B) ∧
    ∀ s B, Formula.satisfies_orderedPairMem_iff(s,B,D') →
      (Formula.satisfies_orderedPairMem_iff(s,B,D) ∨ s∈New)⟫

/-- The union of actual functions on disjoint domains is an actual
function. All claims are about object-level set graphs. -/
theoremₛ sl_function_union_l (Z : M.Models ZF) {F G}
    (hF : M.IsSetFunction I F) (hG : M.IsSetFunction I G)
    (disj : ∀ x y z, M.PairMember I x y F → ¬ M.PairMember I x z G) :
    ∃ H, M.IsSetFunction I H ∧ ∀ x y, M.PairMember I x y H ↔
      (M.PairMember I x y F ∨ M.PairMember I x y G) := by
  obtainₛ H,hH := ⟪F ∪ G⟫
  have read (x y : M.Domain) : M.PairMember I x y H ↔
      (M.PairMember I x y F ∨ M.PairMember I x y G) := by
    constructor
    · rintro ⟨q,hq,hqH⟩
      rcases (hH q).mp hqH with h|h
      · exact Or.inl ⟨q,hq,h⟩
      · exact Or.inr ⟨q,hq,h⟩
    · rintro (⟨q,hq,h⟩|⟨q,hq,h⟩)
      · exact ⟨q,hq,(hH q).mpr (Or.inl h)⟩
      · exact ⟨q,hq,(hH q).mpr (Or.inr h)⟩
  refine ⟨H,⟨fun q hq => ?_,fun x y z hy hz => ?_⟩,read⟩
  · exact ((hH q).mp hq).elim (hF.1 q) (hG.1 q)
  · rcases (read x y).mp hy with hy|hy <;> rcases (read x z).mp hz with hz|hz
    · exact hF.2 x y z hy hz
    · exact False.elim (disj x y z hy hz)
    · exact False.elim (disj x z y hz hy)
    · exact hG.2 x y z hy hz

/-- Every assignment of nonempty domain sets to the newly introduced
sort labels extends the original model by exactly those domains. -/
theoremₛ sl_domain_expansion_exists_l (Z : M.Models ZF) {D S Domains New F NewDomains}
    (hD : M.IsSetFunctionFromTo I D S Domains)
    (hF : M.IsSetFunctionFromTo I F New NewDomains)
    (disj : ∀ s, M.mem s New → ¬ M.mem s S)
    (nonempty : ∀ B, M.mem B NewDomains → ∃ x, M.mem x B) :
    ∃ D', SL_domain_expand_d I D New D' ∧
      ∀ s B, M.PairMember I s B D' ↔ (M.PairMember I s B D ∨ M.PairMember I s B F) := by
  obtain_dep ⟨D',hD',read⟩ := sl_function_union_l I Z hD.1 hF.1
    (fun s a b ha hb => disj s (hF.input_mem_of_pairMember hb) (hD.input_mem_of_pairMember ha))
  refine ⟨D',⟨hD.1,hD',?_,?_,?_⟩,read⟩
  · intro q hq
    obtain_dep ⟨s,B,hcode⟩ := hD.1.1 q hq
    obtain_dep ⟨q',hcode',hq'⟩ := (read s B).mpr (Or.inl ⟨q,hcode,hq⟩)
    exact (I.unique hcode hcode') ▸ hq'
  · intro s hs
    refine ⟨fun ⟨B,hB⟩ => disj s hs (hD.input_mem_of_pairMember hB),?_⟩
    obtain_dep ⟨B,hB,hsB⟩ := hF.2.2 s hs
    exact ⟨B,(read s B).mpr (Or.inr hsB),nonempty B hB⟩
  · intro s B hsB
    exact ((read s B).mp hsB).elim Or.inl (fun h => Or.inr (hF.input_mem_of_pairMember h))

/-- Original domains are unchanged, not just included. -/
theoremₛ sl_old_domains_exact_l {D New D' s B B'}
    (expand : SL_domain_expand_d I D New D')
    (old : M.PairMember I s B D) :
    M.PairMember I s B' D' ↔ B'=B := by
  have old' : M.PairMember I s B D' := by
    obtain_dep ⟨q,hq,hqD⟩ := old
    exact ⟨q,hq,expand.2.2.1 q hqD⟩
  exact ⟨fun h => expand.2.1.2 s B' B h old',fun h => h.symm ▸ old'⟩

/-- Expansion preserves the exact values of every old assigned variable,
while permitting all values in the newly introduced sort. -/
theoremₛ sl_assignment_extension_exists_l (Z : M.Models ZF)
    {P P' a v z}
    (hP' : M.IsSetRelation I P') (ha : SL_typed_assignment_d I P a)
    (sub : M.MemberSubset P P') (fresh : ¬ ∃ y, M.PairMember I v y a)
    (hz : M.PairMember I v z P') :
    ∃ b, SL_typed_assignment_d I P' b ∧ M.MemberSubset a b ∧
      M.PairMember I v z b ∧
      ∀ x y, M.PairMember I x y b ↔
        (x=v ∧ y=z) ∨ M.PairMember I x y a := by
  obtain_dep ⟨b,hb,read⟩ := sl_update_exists I Z hP' ⟨ha.1,fun q hq => sub q (ha.2 q hq)⟩ hz
  have r (x y : M.Domain) : M.PairMember I x y b ↔
      (x=v ∧ y=z) ∨ M.PairMember I x y a := by
    rw [read]
    exact ⟨fun h => h.elim Or.inl (fun h => Or.inr h.2),
      fun h => h.elim Or.inl (fun h => Or.inr ⟨fun e => fresh ⟨y,e ▸ h⟩,h⟩)⟩
  refine ⟨b,hb,?_,(r v z).mpr (Or.inl ⟨rfl,rfl⟩),r⟩
  intro q hq
  obtain_dep ⟨x,y,hcode⟩ := ha.1.1 q hq
  obtain_dep ⟨q',hcode',hq'⟩ := (r x y).mpr (Or.inr ⟨q,hcode,hq⟩)
  exact (I.unique hcode hcode') ▸ hq'

#print axioms sl_domain_expansion_exists_l
#print axioms sl_old_domains_exact_l
#print axioms sl_assignment_extension_exists_l
end YesMetaZFC.SetTheory.Internal
