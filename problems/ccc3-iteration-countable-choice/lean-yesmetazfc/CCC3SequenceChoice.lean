import CCC3Transfer

namespace CCC3Native
open YesMetaZFC.SetTheory Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
include Z

/-- Ordinary ACω on internal ω-indexed sequences of nonempty sets. A is
any containing family and X its union. -/
set_predicate SequenceChoice_d / seqchoice_m (ω) in M using Z,I :=
  ⟪∀ A X F,Formula.satisfies_isFunctionFromTo_iff(F,ω,A) ∧
    (∀ a,a∈X ↔ ∃ B∈A,a∈B) ∧
    (∀ n∈ω,∀ B,Formula.satisfies_orderedPairMem_iff(n,B,F) → ∃ a∈B,a∈B) →
    ∃ g,Formula.satisfies_isFunctionFromTo_iff(g,ω,X) ∧
      ∀ n a B,Formula.satisfies_orderedPairMem_iff(n,a,g) →
        Formula.satisfies_orderedPairMem_iff(n,B,F) → a∈B⟫

theorem choice_equiv_sequence {ω : M.Domain} :
    AComega_d Z ω ↔ SequenceChoice_d Z ω := by
  constructor
  · intro hc A X F ⟨hf,hX,hn⟩
    obtainₛ P,hP := ⟪ω × X⟫ using I
    obtainₛ T,hT := ⟪p∈P | ∃ n a B,kpair_sat_l(p,n,a) ∧
      Formula.satisfies_orderedPairMem_iff(n,B,F) ∧ a∈B⟫ using I
    have read n a : M.PairMember I n a T ↔ M.mem n ω ∧ M.mem a X ∧
        ∃ B,M.PairMember I n B F ∧ M.mem a B := by
      constructor
      · rintro ⟨p,hp,ht⟩
        obtain ⟨hpP,n',a',B,hc,hf,ha⟩ := (hT p).mp ht
        obtain ⟨n'',hwn,a'',hax,hc'⟩ := (hP p).mp hpP
        obtain ⟨rfl,rfl⟩ := I.injective hp hc
        obtain ⟨rfl,rfl⟩ := I.injective hp hc'
        exact ⟨hwn,hax,B,hf,ha⟩
      · rintro ⟨hwn,hax,B,hf,ha⟩
        obtain ⟨p,hp⟩ := I.total n a
        exact ⟨p,hp,(hT p).mpr ⟨(hP p).mpr ⟨n,hwn,a,hax,hp⟩,n,a,B,hp,hf,ha⟩⟩
    obtain ⟨g,hg,prop⟩ := hc X T (fun n hn' => by
      obtain ⟨B,hB,hnB⟩ := hf.2.2 n hn'
      obtain ⟨a,ha,_⟩ := hn n hn' B hnB
      have hax := (hX a).mpr ⟨B,hB,ha⟩
      exact ⟨a,hax,(read n a).mpr ⟨hn',hax,B,hnB,ha⟩⟩)
    exact ⟨g,hg,fun n a B ha hB => by
      obtain ⟨_,_,B',hnB',haB'⟩ := (read n a).mp (prop n a ha)
      exact (hf.1.2 n B' B hnB' hB) ▸ haB'⟩
  · intro hc X T ht
    obtainₛ A,hA,F,hF,read := ⟪n∈ω ↦ B | ∀ a,a∈B ↔ a∈X ∧ Formula.satisfies_orderedPairMem_iff(n,a,T)⟫ using I
    case total =>
      intro n hn
      obtainₛ B,hB := ⟪a∈X | Formula.satisfies_orderedPairMem_iff(n,a,T)⟫ using I
      exact ⟨B,hB⟩
    case unique =>
      exact fun _ _ B C hB hC => Z.1.eq_of_same_members B C (fun a => (hB a).trans (hC a).symm)
    obtainₛ Y,hY := ⟪⋃ A⟫
    have sub : M.MemberSubset Y X := by
      intro a ha
      obtain ⟨B,hBA,haB⟩ := (hY a).mp ha
      obtain ⟨n,hn,hB⟩ := (hA B).mp hBA
      exact ((hB a).mp haB).1
    obtain ⟨g,hg,prop⟩ := hc A Y F ⟨hF,hY,fun n hn B hnB => by
      obtain ⟨a,ha,hta⟩ := ht n hn
      have haB := (((read n B).mp hnB).2 a).mpr ⟨ha,hta⟩
      exact ⟨a,haB,haB⟩⟩
    refine ⟨g,⟨hg.1,hg.2.1,fun n hn => ?_⟩,fun n a h => ?_⟩
    · obtain ⟨a,ha,hna⟩ := hg.2.2 n hn
      exact ⟨a,sub a ha,hna⟩
    · obtain ⟨B,_,hnB⟩ := hF.2.2 n (hg.input_mem_of_pairMember h)
      exact ((((read n B).mp hnB).2 a).mp (prop n a B h hnB)).2

theorem counterexample_without_sequence_choice {ω : M.Domain} (hw : M.IsOmega ω)
    (h : ¬ SequenceChoice_d Z ω) :
    ∃ X P R Q S e C W J L t,AtomicSectionCounterexample_d Z ω X P R Q S e C W J L t :=
  counterexample_without_choice Z hw (fun h' => h ((choice_equiv_sequence Z).mp h'))

set_predicate SequenceNecessity_d / seqnecessity_m () bound in M using Z,I :=
  ⟪∀ ω,Formula.satisfies_isOmega_iff(ω) → ¬ SequenceChoice_d(ω) →
    ∃ X P R Q S e C W J L t,AtomicSectionCounterexample_d(ω,X,P,R,Q,S,e,C,W,J,L,t)⟫
noncomputable def sequenceNecessitySentence : Sentence := ⟨seqnecessity_m,seqnecessity_m_freeClosed⟩

omit Z
theorem sequenceNecessity_models (Z : M.Models ZF) : M.SatisfiesSentence sequenceNecessitySentence := by
  intro free
  exact (seqnecessity_sat_l Z Z.1 ⟨Fin.elim0,free⟩).mpr
    (fun ω hw h => counterexample_without_sequence_choice Z hw h)
theorem sequenceNecessity_derives_ZF : Derives ZF sequenceNecessitySentence := by
  apply FirstOrderSemantics.complete_l
  · apply YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom
    exact ⟨Axioms.extensionality,.extensionality,rfl⟩
  · intro N hN
    exact sequenceNecessity_models hN

#print axioms choice_equiv_sequence
#print axioms sequenceNecessity_derives_ZF

end CCC3Native
