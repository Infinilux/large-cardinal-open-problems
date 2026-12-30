import YesMetaZFC.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.Card.Finite
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

/-! The known implication from power Dedekind finiteness to dual
Dedekind finiteness, proved in every actual model of ZF. The proof
uses inverse images of subsets, not a choice of predecessors. -/
namespace ShenZhou
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate PowerDF_d / powerdf_m (ω X) in M using I :=
  ⟪∃ P, (∀ U, U∈P ↔ U⊆X) ∧
     ¬ Formula.satisfies_cardinalLessOrEqual_iff(ω,P)⟫

set_predicate Iteration_d / iteration_m (ω A f a g) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(g,ω,A) ∧
    (∀ e, Formula.satisfies_isEmpty_iff(e) → Formula.satisfies_orderedPairMem_iff(e,a,g)) ∧
    ∀ i j x y, Formula.satisfies_isSuccessor_iff(j,i) →
      Formula.satisfies_orderedPairMem_iff(i,x,g) →
      Formula.satisfies_orderedPairMem_iff(j,y,g) → Formula.satisfies_orderedPairMem_iff(x,y,f)⟫

set_predicate NoLaterRepeat_d / nolaterrepeat_m (ω g i) in M using I :=
  ⟪∀ j∈ω, i∈j → ∀ x y,
    Formula.satisfies_orderedPairMem_iff(i,x,g) →
    Formula.satisfies_orderedPairMem_iff(j,y,g) → ¬ Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

/-- Actual injection of the model's omega by iterating an injective
self-map from an omitted point. -/
theorem injection_not_onto_omega {ω A f : M.Domain} (hw : M.IsOmega ω)
    (hf : M.IsSetInjectionFromTo I f A A)
    (hno : ¬ M.IsSetSurjectiveOnto I f A A) : M.CardinalLessOrEqual I ω A := by
  classical
  obtain ⟨a,ha,hna⟩ : ∃ a, M.mem a A ∧ ∀ x, ¬ M.PairMember I x a f := by
    apply Classical.byContradiction
    intro no
    exact hno (fun a ha => by
      apply Classical.byContradiction
      intro hn
      exact no ⟨a,ha,fun x hx => hn ⟨x,hf.1.input_mem_of_pairMember hx,hx⟩⟩)
  obtain ⟨g,hg⟩ : ∃ g, Iteration_d Z ω A f a g := ZFC.iterate_l I Z hw hf.1 ha
  have hord := hw.isOrdinal (ZF.modelsKP Z)
  have noRepeat : ∀ i, M.mem i ω → NoLaterRepeat_d Z ω g i := by
    apply hw.induction (NoLaterRepeat_d Z ω g)
    · obtainₛ H,hH := ⟪i∈ω | NoLaterRepeat_d(ω,g,i)⟫ using I
      exact ⟨H,hH⟩
    · intro e he j hj hej x y hex hjy eq
      have exa := hg.1.1.2 e x a hex (hg.2.1 e he)
      obtain ⟨k,hk,hkj⟩ := hw.exists_predecessor_of_mem_of_nonempty Z hj ⟨e,hej⟩
      obtain ⟨v,_,hkv⟩ := hg.1.2.2 k hk
      have hvy := hg.2.2 k j v y hkj hkv hjy
      exact hna v (exa ▸ eq.symm ▸ hvy)
    · intro i hi ih s hs j hj hsj x y hsx hjy eq
      obtain ⟨k,hk,hkj⟩ := hw.exists_predecessor_of_mem_of_nonempty Z hj ⟨s,hsj⟩
      have hik : M.mem i k := by
        rcases (hkj s).mp hsj with h|same
        · exact (hw.members_areOrdinals (ZF.modelsKP Z) k hk).transitive s h i hs.predecessor_mem
        · have se := Z.1.eq_of_same_members s k same
          exact se ▸ hs.predecessor_mem
      obtain ⟨u,_,hiu⟩ := hg.1.2.2 i hi
      obtain ⟨v,_,hkv⟩ := hg.1.2.2 k hk
      have hux := hg.2.2 i s u x hs hiu hsx
      have hvy := hg.2.2 k j v y hkj hkv hjy
      exact ih k hk hik u v hiu hkv (hf.2 u v x hux (eq.symm ▸ hvy))
  refine ⟨g, hg.1, ?_⟩
  intro i j x hix hjx
  have hi := hg.1.input_mem_of_pairMember hix
  have hj := hg.1.input_mem_of_pairMember hjx
  rcases hord.compare_eq_l Z.1 hi hj with eq|hlt|hgt
  · exact eq
  · exact False.elim (noRepeat i hi j hj hlt x x hix hjx rfl)
  · exact False.elim (noRepeat j hj i hi hgt x x hjx hix rfl)

set_predicate Preimage_d / preimage_m (X f U V) in M using I :=
  ⟪∀ x, x∈V ↔ x∈X ∧ ∃ y, Formula.satisfies_orderedPairMem_iff(x,y,f) ∧ y∈U⟫

theorem preimage_exists {X f U : M.Domain} : ∃ V, Preimage_d Z X f U V := by
  obtainₛ V,hV := ⟪x∈X | ∃ y, Formula.satisfies_orderedPairMem_iff(x,y,f) ∧ y∈U⟫ using I
  exact ⟨V,hV⟩

theorem preimage_unique {X f U V W : M.Domain} (hV : Preimage_d Z X f U V)
    (hW : Preimage_d Z X f U W) : V=W :=
  Z.1.eq_of_same_members V W (fun x => (hV x).trans (hW x).symm)

/-- Goldstern's known elementary implication: the actual powerset of
a power Dedekind finite set admits no injective nonsurjective self-map.
The inverse-image operator of any noninjective surjection would be one. -/
theorem powerDF_surjective_injective {ω X f : M.Domain} (hw : M.IsOmega ω)
    (hPDF : PowerDF_d Z ω X)
    (hf : M.IsSetFunctionFromTo I f X X) (onto : M.IsSetSurjectiveOnto I f X X) :
    M.IsSetInjective I f := by
  obtain ⟨P,hP,hDF⟩ := hPDF
  obtainₛ g,hg,gr := ⟪U∈P ↦ V∈P | Preimage_d(X,f,U,V)⟫ using I
  case total => exact fun U _ => preimage_exists Z (X:=X) (f:=f) (U:=U)
  case unique => exact fun _ _ _ _ h h' => preimage_unique Z h h'
  case bound => exact fun _ V _ h => (hP V).mpr (fun x hx => ((h x).mp hx).1)
  have hinj : M.IsSetInjectionFromTo I g P P := ⟨hg,fun U U' V hUV hU'V => by
    obtain ⟨hUP,hV⟩ := (gr U V).mp hUV
    obtain ⟨hU'P,hV'⟩ := (gr U' V).mp hU'V
    apply Z.1.eq_of_same_members U U'
    intro y
    have move (h : M.mem y X) : M.mem y U ↔ M.mem y U' := by
      obtain ⟨x,hx,hxy⟩ := onto y h
      constructor
      · intro hy
        have hxV := (hV x).mpr ⟨hx,y,hxy,hy⟩
        obtain ⟨_,z,hxz,hz⟩ := (hV' x).mp hxV
        exact (hf.1.2 x z y hxz hxy) ▸ hz
      · intro hy
        have hxV := (hV' x).mpr ⟨hx,y,hxy,hy⟩
        obtain ⟨_,z,hxz,hz⟩ := (hV x).mp hxV
        exact (hf.1.2 x z y hxz hxy) ▸ hz
    exact ⟨fun hy => (move ((hP U).mp hUP y hy)).mp hy,
      fun hy => (move ((hP U').mp hU'P y hy)).mpr hy⟩⟩
  have hgs : M.IsSetSurjectiveOnto I g P P := by
    apply Classical.byContradiction
    intro h
    exact hDF (injection_not_onto_omega Z hw hinj h)
  intro x y b hxb hyb
  obtainₛ V,hV := ⟪{x}⟫
  have hxX := hf.input_mem_of_pairMember hxb
  have hyX := hf.input_mem_of_pairMember hyb
  have hVP := (hP V).mpr (fun a ha => ((hV a).mp ha).symm ▸ hxX)
  obtain ⟨U,_,hUV⟩ := hgs V hVP
  have pre := ((gr U V).mp hUV).2
  obtain ⟨_,c,hxc,hcU⟩ := (pre x).mp ((hV x).mpr rfl)
  have hbU : M.mem b U := (hf.1.2 x c b hxc hxb) ▸ hcU
  have hyV := (pre y).mpr ⟨hyX,b,hyb,hbU⟩
  exact ((hV y).mp hyV).symm

#print axioms injection_not_onto_omega
#print axioms powerDF_surjective_injective
end ShenZhou
