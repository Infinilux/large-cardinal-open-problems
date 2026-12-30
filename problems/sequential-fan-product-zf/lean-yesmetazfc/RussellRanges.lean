import FanBasics
import YesMetaZFC.SetTheory.Card.FiniteFiber

namespace SequentialFan
open YesMetaZFC.SetTheory InnerModel Definitional.Project Combinatorics
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
include Z

set_predicate Fibre_d / fibre_m (g y V) in M using I :=
  ⟪∀ x, x∈V ↔ Formula.satisfies_orderedPairMem_iff(x,y,g)⟫
set_predicate PairFibre_d / pairFibre_m (g y) in M using Z,I :=
  ⟪∃ a b, ¬ Formula.satisfies_extensionalEq_iff_eq(a,b) ∧ ∀ x,
      Formula.satisfies_orderedPairMem_iff(x,y,g) ↔
        Formula.satisfies_extensionalEq_iff_eq(x,a) ∨ Formula.satisfies_extensionalEq_iff_eq(x,b)⟫
/-- A sequence of disjoint pairs, represented by its fibre-index map. No
infinite subfamily admits an internal choice function. -/
set_predicate Russell_d / russell_m (ω B ν) in M using Z,I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(ν,B,ω) ∧ (∀ n∈ω, PairFibre_d(ν,n)) ∧
      ∀ J, J⊆ω → ∀ c, Formula.satisfies_isFunctionFromTo_iff(c,J,B) →
        (∀ n b, Formula.satisfies_orderedPairMem_iff(n,b,c) → Formula.satisfies_orderedPairMem_iff(b,n,ν)) →
          Finite_d(ω,J)⟫

theorem Russell.fibre_fin {ω B ν n V : M.Domain} (hw : M.IsOmega ω)
    (h : Russell_d Z ω B ν) (hn : M.mem n ω) (hV : Fibre_d Z ν n V) :
    Finite_d I ω V := by
  obtain ⟨a,b,_,read⟩ := h.2.1 n hn
  obtainₛ e,he := ⟪∅[M]⟫
  obtainₛ U,hU := ⟪{a}⟫
  have hu := ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw he) (fun x =>
    (hU x).trans (or_iff_right (he x)).symm)
  exact ZF.finite_insert_l I Z hw hu (fun x => (hV x).trans ((read x).trans
    (or_congr (hU x).symm Iff.rfl)))

theorem Russell.onto {ω B ν : M.Domain} (h : Russell_d Z ω B ν) :
    M.IsSetSurjectiveOnto I ν B ω := by
  intro n hn
  obtain ⟨a,b,_,read⟩ := h.2.1 n hn
  have hb := (read a).mpr (Or.inl rfl)
  exact ⟨a,h.1.input_mem_of_pairMember hb,hb⟩

/-- Finite preimage lemma in ZF, with no simultaneous choice from fibres. -/
theorem finite_preimage {ω X Y g : M.Domain} (hw : M.IsOmega ω)
    (hg : M.IsSetFunctionFromTo I g X Y) (hY : Finite_d I ω Y)
    (fib : ∀ y V, M.mem y Y → Fibre_d Z g y V → Finite_d I ω V) :
    Finite_d I ω X := by
  obtainₛ D,hD,F,hF,read := ⟪y∈Y ↦ V | Fibre_d(g,y,V)⟫ using I
  case total =>
    intro y hy
    obtainₛ V,hV := ⟪x∈X | Formula.satisfies_orderedPairMem_iff(x,y,g)⟫ using I
    exact ⟨V,fun x => (hV x).trans ⟨And.right,fun h => ⟨hg.input_mem_of_pairMember h,h⟩⟩⟩
  case unique => exact fun y _ V W hv hW => Z.1.eq_of_same_members V W (fun x => (hv x).trans (hW x).symm)
  have hd := ZF.finite_image_l I Z hw hY hF (fun V hV => by
    obtain ⟨y,hy,hV⟩ := (hD V).mp hV
    exact ⟨y,hy,(read y V).mpr ⟨hy,hV⟩⟩)
  apply ZF.finite_union_family_l I Z hw hd
  · intro V hv
    obtain ⟨y,hy,hv⟩ := (hD V).mp hv
    exact fib y V hy hv
  · intro x
    constructor
    · intro hx
      obtain ⟨y,hy,hxy⟩ := hg.2.2 x hx
      obtain ⟨V,hV,hyV⟩ := hF.2.2 y hy
      exact ⟨V,hV,((read y V).mp hyV).2 x |>.mpr hxy⟩
    · rintro ⟨V,hV,hx⟩
      obtain ⟨y,hy,hv⟩ := (hD V).mp hV
      exact hg.input_mem_of_pairMember ((hv x).mp hx)

set_predicate LevelAt_d / levelAt_m (g ν j n) in M using Z,I :=
  ⟪∃ b, Formula.satisfies_orderedPairMem_iff(j,b,g) ∧ Formula.satisfies_orderedPairMem_iff(b,n,ν)⟫
set_predicate FirstAt_d / firstAt_m (g ν j n) in M using Z,I :=
  ⟪LevelAt_d(g,ν,j,n) ∧ ∀ k∈j, ¬ LevelAt_d(g,ν,k,n)⟫
set_predicate FirstChoice_d / firstChoice_m (g ν n b) in M using Z,I :=
  ⟪∃ j, FirstAt_d(g,ν,j,n) ∧ Formula.satisfies_orderedPairMem_iff(j,b,g)⟫

theorem Russell.partial_range_fin {ω B ν J g R : M.Domain}
    (hw : M.IsOmega ω) (h : Russell_d Z ω B ν) (hJ : M.MemberSubset J ω)
    (hg : M.IsSetFunctionFromTo I g J B) (hr : M.IsRangeOf I R g) :
    Finite_d I ω R := by
  obtainₛ D,hD := ⟪n∈ω | ∃ j∈J, LevelAt_d(g,ν,j,n)⟫ using I
  have subD : M.MemberSubset D ω := fun n hn => ((hD n).mp hn).1
  have first n (hn : M.mem n D) : ∃ j, M.mem j J ∧ FirstAt_d Z g ν j n := by
    obtainₛ H,hH := ⟪j∈J | LevelAt_d(g,ν,j,n)⟫ using I
    obtain ⟨_,j,hj,hjn⟩ := (hD n).mp hn
    obtain ⟨k,hk,hmin⟩ := (hw.isOrdinal K).least_eq_l Z.1 (fun i hi => hJ i ((hH i).mp hi).1)
      ⟨j,(hH j).mpr ⟨hj,hjn⟩⟩
    refine ⟨k,((hH k).mp hk).1,((hH k).mp hk).2,?_⟩
    intro l hl hln
    obtain ⟨b,hlb,hbn⟩ := hln
    have hlH := (hH l).mpr ⟨hg.input_mem_of_pairMember hlb,b,hlb,hbn⟩
    rcases hmin l hlH with e|h
    · exact KP.mem_irrefl_d K k (e ▸ hl)
    · exact KP.mem_irrefl_d K l ((hw.members_areOrdinals K l (hJ l ((hH l).mp hlH).1)).transitive k h l hl)
  obtainₛ c,hc,read := ⟪n∈D ↦ b∈B | FirstChoice_d(g,ν,n,b)⟫ using I
  case total =>
    intro n hn
    obtain ⟨j,hj,hfirst⟩ := first n hn
    obtain ⟨b,hjb,_⟩ := hfirst.1
    exact ⟨b,j,hfirst,hjb⟩
  case unique =>
    intro n hn b b' hb hb'
    obtain ⟨j,hj,hjb⟩ := hb
    obtain ⟨k,hk,hkb⟩ := hb'
    rcases (hw.isOrdinal K).compare_eq_l Z.1 (hJ j (hg.input_mem_of_pairMember hjb)) (hJ k (hg.input_mem_of_pairMember hkb)) with rfl|hl|hl
    · exact hg.1.2 j b b' hjb hkb
    · exact (hk.2 j hl hj.1).elim
    · exact (hj.2 k hl hk.1).elim
  case bound =>
    intro n b _ hb
    obtain ⟨j,_,hjb⟩ := hb
    exact hg.output_mem_of_pairMember hjb
  have finD := h.2.2 D subD c hc (fun n b hnb => by
    obtain ⟨_,j,hj,hjb⟩ := (read n b).mp hnb
    obtain ⟨a,hja,han⟩ := hj.1
    exact hg.1.2 j a b hja hjb ▸ han)
  have rsub : M.MemberSubset R B := fun b hb => ((hr b).mp hb).elim fun j hj => hg.output_mem_of_pairMember hj
  obtainₛ f,hf := ⟪ν ↾ R⟫ using I
  -- the restriction has range inside D
  have ff : M.IsSetFunctionFromTo I f R ω := hf.isSetFunctionFromTo h.1 rsub
  have fD : M.IsSetFunctionFromTo I f R D := ⟨ff.1,ff.2.1,fun b hb => by
    obtain ⟨n,hn,hbn⟩ := ff.2.2 b hb
    obtain ⟨j,hjb⟩ := (hr b).mp hb
    exact ⟨n,(hD n).mpr ⟨hn,j,hg.input_mem_of_pairMember hjb,b,hjb,((hf.2 b n).mp hbn).2⟩,hbn⟩⟩
  apply finite_preimage Z hw fD finD
  intro n V hn hv
  obtainₛ W,hW := ⟪b∈B | Formula.satisfies_orderedPairMem_iff(b,n,ν)⟫ using I
  have fW : Fibre_d Z ν n W := fun b => (hW b).trans ⟨And.right,fun hbn => ⟨h.1.input_mem_of_pairMember hbn,hbn⟩⟩
  exact ZF.finite_subset_l I Z (Russell.fibre_fin Z hw h (subD n hn) fW)
    (fun b hb => (fW b).mpr ((hf.2 b n).mp ((hv b).mp hb)).2)

end SequentialFan
