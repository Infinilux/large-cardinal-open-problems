import CanonicalPspace
import YesMetaZFC.SetTheory.Card.FiniteFamilySpace

namespace TachtsisWajch
open YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable (Z : M.Models ZF)
include Z

theorem common_transversal {ω X F : M.Domain} (hω : M.IsOmega ω)
    (hσ : SigmaClosed_d I ω X) (hF : M.CardinalLessOrEqual I F ω)
    (fin : ∀ A, M.mem A F → FiniteEdges_d I ω X A)
    (hit : ∀ A, M.mem A F → ∃ D, CountSub_d I ω X D ∧ Trans_d A D) :
    ∃ U, CountSub_d I ω X U ∧ ∀ A, M.mem A F → Trans_d A U := by
  obtainₛ G,hG,f,hf,reads := ⟪A ∈ F ↦ D | EssentialSet_d(ω,X,A,D)⟫ using I
  case total => exact fun _ _ => essential_set_exists I Z
  case unique => exact fun _ _ _ _ => essential_unique I Z
  have countG := count_image I Z hω hF hf
    (fun D hD => ((hG D).mp hD).imp fun A hA => ⟨hA.1,(reads A D).mpr hA⟩)
  have smallG : ∀ D, M.mem D G → CountSub_d I ω X D := by
    intro D hD
    obtain ⟨A,hA,hD⟩ := (hG D).mp hD
    exact ⟨fun x hx => ((hD x).mp hx).1,essentials_countable I Z hω hσ (fin A hA) hD⟩
  obtain ⟨U,hU⟩ := KP.exists_union (ZF.modelsKP Z) G
  refine ⟨U,⟨fun x hx => by
    obtain ⟨D,hD,hx⟩ := (hU x).mp hx
    exact (smallG D hD).1 x hx,
    hσ G countG smallG U hU⟩,?_⟩
  intro A hA e he
  obtain ⟨D,hD,hread⟩ := hf.2.2 A hA
  obtain ⟨C,hC,hTC⟩ := hit A hA
  obtain ⟨x,hxe,hxD⟩ := essentials_transversal I Z hω (fin A hA) ((reads A D).mp hread).2 hC hTC e he
  exact ⟨x,hxe,(hU x).mpr ⟨D,hD,hxD⟩⟩

set_predicate TransFamily_d / transfamily_m (ω X A C) in M using I :=
  ⟪∀ D, D ∈ C ↔ CountSub_d(ω,X,D) ∧ Trans_d(A,D)⟫

set_predicate ChoiceOf_d / choiceof_m (G f) in M using I :=
  ⟪∃ R, Formula.satisfies_isFunctionFromTo_iff(f,G,R) ∧
    ∀ C ∈ G, ∃ D ∈ C, Formula.satisfies_orderedPairMem_iff(C,D,f)⟫

set_predicate TransFamilyList_d / transfamilylist_m (ω X F G) in M using I :=
  ⟪∀ C, C ∈ G ↔ ∃ A ∈ F, TransFamily_d(ω,X,A,C)⟫

/-- Definition 7.7(1), PS0(I) and PS0(II), even for all countable families. -/
theorem cuc_PS0I_PS0II {ω X F G : M.Domain} (hω : M.IsOmega ω)
    (hCUC : CUC_d I ω) (countF : M.CardinalLessOrEqual I F ω)
    (fin : ∀ A, M.mem A F → FiniteEdges_d I ω X A)
    (hit : ∀ A, M.mem A F → ∃ D, CountSub_d I ω X D ∧ Trans_d A D)
    (fam : TransFamilyList_d I ω X F G) :
    ∃ U, CountSub_d I ω X U ∧ (∀ C, M.mem C G → M.mem U C) ∧ ∃ f, ChoiceOf_d I G f := by
  obtain ⟨U,hU,hitU⟩ := common_transversal I Z hω (cuc_local I hCUC) countF fin hit
  have hu : ∀ C, M.mem C G → M.mem U C := by
    intro C hC
    obtain ⟨A,hA,hC⟩ := (fam C).mp hC
    exact (hC U).mpr ⟨hU,hitU A hA⟩
  obtainₛ R,hR := ⟪{U}⟫
  obtainₛ f,hf,reads := ⟪C ∈ G ↦ D ∈ R | D = U⟫ using I
  exact ⟨U,hU,hu,f,R,hf,fun C hC => ⟨U,hu C hC,(reads C U).mpr ⟨hC,rfl⟩⟩⟩

set_predicate FiniteHitBlock_d / finitehitblock_m (ω A B) in M using I :=
  ⟪B ⊆ A ∧ (∃ e ∈ B, e ∈ B) ∧
    ∃ D, Finite_d(ω,D) ∧ (∀ x ∈ D, ∃ e ∈ B, x ∈ e) ∧ Trans_d(B,D)⟫

set_predicate FiniteHitPartition_d / finitehitpartition_m (ω A P) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(P,ω) ∧
    (∀ B ∈ P, FiniteHitBlock_d(ω,A,B)) ∧
    ∀ e ∈ A, ∃ B ∈ P, e ∈ B ∧ ∀ C ∈ P, e ∈ C → Formula.satisfies_extensionalEq_iff_eq(C,B)⟫

set_predicate PartitionFamily_d / partitionfamily_m (ω A C) in M using I :=
  ⟪∀ P, P ∈ C ↔ FiniteHitPartition_d(ω,A,P)⟫

set_predicate PatternBlock_d / patternblock_m (A H Q B) in M :=
  ⟪∀ e, e ∈ B ↔ e ∈ A ∧ ∀ x, x ∈ Q ↔ x ∈ e ∧ x ∈ H⟫

set_predicate PatternPartition_d / patternpartition_m (A H P) in M :=
  ⟪∀ B, B ∈ P ↔ (∃ e ∈ B, e ∈ B) ∧ ∃ Q, PatternBlock_d(A,H,Q,B)⟫

theorem pattern_partition {ω X A H : M.Domain} (hω : M.IsOmega ω)
    (fin : FiniteEdges_d I ω X A) (small : CountSub_d I ω X H) (hit : Trans_d A H) :
    ∃ P, PatternPartition_d A H P ∧ FiniteHitPartition_d I ω A P := by
  obtainₛ identity,hid := ⟪idₛ(ω)⟫ using I
  obtain ⟨F,hF,countF⟩ := ZF.finite_family_space_l I Z hω
    ⟨ZF.omega_cardinal_l I Z hω,identity,hid.1⟩ small.2
  obtainₛ G,hG,f,hf,reads := ⟪Q ∈ F ↦ B | PatternBlock_d(A,H,Q,B)⟫ using I
  case total =>
    intro Q _
    obtainₛ B,hB := ⟪e ∈ A | ∀ x, x ∈ Q ↔ x ∈ e ∧ x ∈ H⟫
    exact ⟨B,hB⟩
  case unique =>
    exact fun _ _ B B' hB hB' => Z.1.eq_of_same_members B B' (fun e => (hB e).trans (hB' e).symm)
  have countG := count_image I Z hω countF hf
    (fun B hB => ((hG B).mp hB).imp fun Q hQ => ⟨hQ.1,(reads Q B).mpr hQ⟩)
  obtainₛ P,hP := ⟪B ∈ G | ∃ e ∈ B, e ∈ B⟫
  refine ⟨P,?_,count_subset I Z countG (fun B hB => ((hP B).mp hB).1),?_,?_⟩
  · intro B
    constructor
    · intro hB
      obtain ⟨hB,he⟩ := (hP B).mp hB
      obtain ⟨Q,_,hQ⟩ := (hG B).mp hB
      exact ⟨he,Q,hQ⟩
    · rintro ⟨⟨e,he,_⟩,Q,hQ⟩
      have hQe : M.MemberSubset Q e := fun x hx => ((((hQ e).mp he).2 x).mp hx).1
      have hQH : M.MemberSubset Q H := fun x hx => ((((hQ e).mp he).2 x).mp hx).2
      have hQF := (hF Q).mpr ⟨hQH,ZF.finite_subset_l I Z (fin e ((hQ e).mp he).1).2 hQe⟩
      exact (hP B).mpr ⟨(hG B).mpr ⟨Q,hQF,hQ⟩,e,he,he⟩
  · intro B hB
    obtain ⟨hB, e,he,_⟩ := (hP B).mp hB
    obtain ⟨Q,hQF,hQ⟩ := (hG B).mp hB
    refine ⟨fun e he => ((hQ e).mp he).1,⟨e,he,he⟩,Q,((hF Q).mp hQF).2,?_,?_⟩
    · intro x hx
      exact ⟨e,he,((((hQ e).mp he).2 x).mp hx).1⟩
    · intro e he
      obtain ⟨x,hxe,hxH⟩ := hit e ((hQ e).mp he).1
      exact ⟨x,hxe,(((hQ e).mp he).2 x).mpr ⟨hxe,hxH⟩⟩
  · intro e he
    obtainₛ Q,hQ := ⟪x ∈ e | x ∈ H⟫
    have hQF := (hF Q).mpr ⟨fun x hx => ((hQ x).mp hx).2,
      ZF.finite_subset_l I Z (fin e he).2 (fun x hx => ((hQ x).mp hx).1)⟩
    obtain ⟨B,hB,hread⟩ := hf.2.2 Q hQF
    have block := ((reads Q B).mp hread).2
    have heB := (block e).mpr ⟨he,hQ⟩
    refine ⟨B,(hP B).mpr ⟨hB,e,heB,heB⟩,heB,?_⟩
    intro C hC heC
    obtain ⟨R,_,rblock⟩ := (hG C).mp ((hP C).mp hC).1
    have eq := Z.1.eq_of_same_members Q R (fun x => (hQ x).trans (((rblock e).mp heC).2 x).symm)
    subst R
    exact Z.1.eq_of_same_members C B (fun a => (rblock a).trans (block a).symm)

theorem countable_partition_yields_transversal {ω X A P : M.Domain}
    (hω : M.IsOmega ω) (hσ : SigmaClosed_d I ω X) (fin : FiniteEdges_d I ω X A)
    (part : FiniteHitPartition_d I ω A P) : ∃ H, CountSub_d I ω X H ∧ Trans_d A H := by
  have bhit : ∀ B, M.mem B P → ∃ D, CountSub_d I ω X D ∧ Trans_d B D := by
    intro B hB
    obtain ⟨_,_,D,hD,sub,hd⟩ := part.2.1 B hB
    refine ⟨D,⟨fun x hx => ?_,ZF.finite_countable_l I Z hω hD⟩,hd⟩
    obtain ⟨e,he,hxe⟩ := sub x hx
    exact (fin e ((part.2.1 B hB).1 e he)).1 x hxe
  obtain ⟨H,hH,hit⟩ := common_transversal I Z hω hσ part.1
    (fun B hB e he => fin e ((part.2.1 B hB).1 e he)) bhit
  exact ⟨H,hH,fun e he => by
    obtain ⟨B,hB,heB,_⟩ := part.2.2 e he
    exact hit B hB e heB⟩

set_predicate CanonicalPartition_d / canonicalpartition_m (ω X A P) in M using I :=
  ⟪∃ H, EssentialSet_d(ω,X,A,H) ∧ PatternPartition_d(A,H,P)⟫

theorem canonical_partition {ω X A : M.Domain} (hω : M.IsOmega ω)
    (hσ : SigmaClosed_d I ω X) (fin : FiniteEdges_d I ω X A)
    (h : ∃ P, FiniteHitPartition_d I ω A P) :
    ∃ P, CanonicalPartition_d I ω X A P ∧ FiniteHitPartition_d I ω A P := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨C,hC,hitC⟩ := countable_partition_yields_transversal I Z hω hσ fin hP
  obtain ⟨H,hH⟩ := essential_set_exists I Z (ω := ω) (X := X) (A := A)
  have smallH : CountSub_d I ω X H := ⟨fun x hx => ((hH x).mp hx).1,essentials_countable I Z hω hσ fin hH⟩
  obtain ⟨R,hR,part⟩ := pattern_partition I Z hω fin smallH (essentials_transversal I Z hω fin hH hC hitC)
  exact ⟨R,⟨H,hH,hR⟩,part⟩

theorem canonical_partition_unique {ω X A P R : M.Domain}
    (hP : CanonicalPartition_d I ω X A P) (hR : CanonicalPartition_d I ω X A R) : P = R := by
  obtain ⟨H,hH,hP⟩ := hP
  obtain ⟨J,hJ,hR⟩ := hR
  have eq := essential_unique I Z hH hJ
  subst J
  exact Z.1.eq_of_same_members P R (fun B => (hP B).trans (hR B).symm)

theorem partition_carrier_unique {ω A A' P : M.Domain}
    (h : FiniteHitPartition_d I ω A P) (h' : FiniteHitPartition_d I ω A' P) : A = A' := by
  apply Z.1.eq_of_same_members A A'
  intro e
  constructor
  · intro he
    obtain ⟨B,hB,heB,_⟩ := h.2.2 e he
    exact (h'.2.1 B hB).1 e heB
  · intro he
    obtain ⟨B,hB,heB,_⟩ := h'.2.2 e he
    exact (h.2.1 B hB).1 e heB

set_predicate PartitionFamilyList_d / partitionfamilylist_m (ω F G) in M using I :=
  ⟪∀ C, C ∈ G ↔ ∃ A ∈ F, PartitionFamily_d(ω,A,C)⟫

set_predicate PartitionChoice_d / partitionchoice_m (ω X F C P) in M using I :=
  ⟪∃ A ∈ F, PartitionFamily_d(ω,A,C) ∧ CanonicalPartition_d(ω,X,A,P) ∧ P ∈ C⟫

/-- Definition 7.7(2), PS0(C): choice function on the actual family of
partition families, not merely one partition for each labelled index. -/
theorem cuc_PS0C {ω X F G : M.Domain} (hω : M.IsOmega ω)
    (hCUC : CUC_d I ω) (fin : ∀ A, M.mem A F → FiniteEdges_d I ω X A)
    (hit : ∀ A, M.mem A F → ∃ P, FiniteHitPartition_d I ω A P)
    (fam : PartitionFamilyList_d I ω F G) : ∃ f, ChoiceOf_d I G f := by
  obtainₛ R,hR,f,hf,reads := ⟪C ∈ G ↦ P | PartitionChoice_d(ω,X,F,C,P)⟫ using I
  case total =>
    intro C hC
    obtain ⟨A,hA,hC'⟩ := (fam C).mp hC
    obtain ⟨P,hP,part⟩ := canonical_partition I Z hω (cuc_local I hCUC) (fin A hA) (hit A hA)
    exact ⟨P,A,hA,hC',hP,(hC' P).mpr part⟩
  case unique =>
    intro C _ P R hP hR
    obtain ⟨A,_,hc,hP,hPC⟩ := hP
    obtain ⟨A',_,hc',hR,_⟩ := hR
    have eq := partition_carrier_unique I Z ((hc P).mp hPC) ((hc' P).mp hPC)
    subst A'
    exact canonical_partition_unique I Z hP hR
  refine ⟨f,R,hf,?_⟩
  intro C hC
  obtain ⟨P,_,hread⟩ := hf.2.2 C hC
  obtain ⟨A,_,_,_,hPC⟩ := ((reads C P).mp hread).2
  exact ⟨P,hPC,hread⟩

/-- These predicates require stronger universal conclusions: arbitrary
countable families, and even possibly empty/small edge families. In particular
they cover every denumerable family of nonempty or uncountable edge families
in Definition 7.7. -/
set_predicate PS0I_d / ps0I_m (ω) in M using I :=
  ⟪∀ X F G, Formula.satisfies_cardinalLessOrEqual_iff(F,ω) →
    (∀ A ∈ F, FiniteEdges_d(ω,X,A)) →
    (∀ A ∈ F, ∃ D, CountSub_d(ω,X,D) ∧ Trans_d(A,D)) →
    TransFamilyList_d(ω,X,F,G) → ∃ U, CountSub_d(ω,X,U) ∧ ∀ C ∈ G, U ∈ C⟫

set_predicate PS0II_d / ps0II_m (ω) in M using I :=
  ⟪∀ X F G, Formula.satisfies_cardinalLessOrEqual_iff(F,ω) →
    (∀ A ∈ F, FiniteEdges_d(ω,X,A)) →
    (∀ A ∈ F, ∃ D, CountSub_d(ω,X,D) ∧ Trans_d(A,D)) →
    TransFamilyList_d(ω,X,F,G) → ∃ f, ChoiceOf_d(G,f)⟫

set_predicate PS0C_d / ps0C_m (ω) in M using I :=
  ⟪∀ X F G, (∀ A ∈ F, FiniteEdges_d(ω,X,A)) →
    (∀ A ∈ F, ∃ P, FiniteHitPartition_d(ω,A,P)) →
    PartitionFamilyList_d(ω,F,G) → ∃ f, ChoiceOf_d(G,f)⟫

/-- All alternatives in the literal source Question 11.1 hold, not merely
one. The source's countability and nonemptiness restrictions are weaker
than the scope established for these variants. -/
theorem question_11_1_all {ω : M.Domain} (hω : M.IsOmega ω) (h : CUC_d I ω) :
    PS0_d I ω ∧ PS0I_d I ω ∧ PS0II_d I ω ∧ PS0C_d I ω := by
  refine ⟨question_11_1 I Z hω h,?_,?_,?_⟩
  · intro X F G countF fin hit fam
    obtain ⟨U,hU,hitU,_⟩ := cuc_PS0I_PS0II I Z hω h countF fin hit fam
    exact ⟨U,hU,hitU⟩
  · intro X F G countF fin hit fam
    obtain ⟨_,_,_,hf⟩ := cuc_PS0I_PS0II I Z hω h countF fin hit fam
    exact hf
  · intro X F G fin hit fam
    exact cuc_PS0C I Z hω h fin hit fam

end TachtsisWajch

#print axioms TachtsisWajch.common_transversal
#print axioms TachtsisWajch.cuc_PS0I_PS0II
#print axioms TachtsisWajch.cuc_PS0C

#print axioms TachtsisWajch.question_11_1_all
