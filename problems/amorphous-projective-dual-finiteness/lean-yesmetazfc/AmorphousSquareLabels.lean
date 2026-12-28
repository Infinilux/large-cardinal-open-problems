import AmorphousLabelConnection
import YesMetaZFC.SetTheory.Card.FiniteChoice

/-! Two input masks with a single actual chosen enumeration per component.
All finite choices of enumerations and type representatives are performed
by native ZF's internal finite-choice theorem. -/
namespace HuMaoShen
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate SquareComponentLabel_d / squarecomponentlabel_m (d D S S' h g zero one x l) in M using Z,I :=
  ⟪(x∈D ∧ kpair_sat_l(l,zero,x)) ∨
    (x∉D ∧ ∃ j C p s r i J K a b c, Formula.satisfies_orderedPairMem_iff(j,C,h) ∧ x∈C ∧
      Formula.satisfies_orderedPairMem_iff(j,p,g) ∧ kpair_sat_l(p,s,r) ∧
      Formula.satisfies_orderedPairMem_iff(i,x,s) ∧ inputmask_sat_l(d,S,s,J) ∧
      inputmask_sat_l(d,S',s,K) ∧ kpair_sat_l(a,J,K) ∧
      kpair_sat_l(b,a,i) ∧ kpair_sat_l(c,r,b) ∧ kpair_sat_l(l,one,c))⟫

theorem fixed_square_component_label_carrier {ω d D Rep : M.Domain}
    (hw : M.IsOmega ω) (hd : M.mem d ω) (hD : Finite_d I ω D) (hRep : Finite_d I ω Rep) :
    ∃ B, Finite_d I ω B ∧
      ∀ T H S S₂ Y Lrel, OutsidePartition_d D T H → Finite_d I ω T →
        (∀ C, M.mem C H → ∃ s r, M.IsSetBijectionFromTo I s d C ∧ M.mem r Rep ∧ M.PairMember I s r Lrel) →
        (∀ C C' s t r, M.mem C H → M.mem C' H → C≠C' →
          M.IsSetBijectionFromTo I s d C → M.IsSetBijectionFromTo I t d C' →
          M.mem r Rep → M.PairMember I s r Lrel → M.PairMember I t r Lrel →
          (∀ i x y, M.PairMember I i x s → M.PairMember I i y t → (M.mem x S ↔ M.mem y S)) →
          (∀ i x y, M.PairMember I i x s → M.PairMember I i y t → (M.mem x S₂ ↔ M.mem y S₂)) →
          ∀ W, M.mem W Y →
            ∀ i x y, M.PairMember I i x s → M.PairMember I i y t → (M.mem x W ↔ M.mem y W)) →
        ∃ q, M.IsSetFunctionFromTo I q T B ∧
          ∀ W, M.mem W Y →
            ∀ x y l, M.PairMember I x l q → M.PairMember I y l q → (M.mem x W ↔ M.mem y W) := by
  obtainₛ zero,hzero := ⟪∅[M]⟫
  obtainₛ one,hone := ⟪{zero}⟫
  have noEq : zero ≠ one := fun eq => hzero zero (eq.symm ▸ (hone zero).mpr rfl)
  have onefin := ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw hzero)
    (fun x => (hone x).trans (or_iff_right (hzero x)).symm)
  obtainₛ Tag,hTag := ⟪{one}⟫
  have Kfin := ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw hzero)
    (fun x => (hTag x).trans (or_iff_right (hzero x)).symm)
  have dfin : Finite_d I ω d := ⟨d,hd,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  obtainₛ Msk,hMsk := ⟪𝒫(d)⟫
  have Mskfin := ZF.finite_power_l Z I hw dfin hMsk
  obtainₛ Msk2,hMsk2 := ⟪Msk × Msk⟫ using I
  have Msk2fin := ZF.finite_product_l I Z hw Mskfin Mskfin hMsk2
  obtainₛ MD,hMD := ⟪Msk2 × d⟫ using I
  have MDfin := ZF.finite_product_l I Z hw Msk2fin dfin hMD
  obtainₛ RMD,hRMD := ⟪Rep × MD⟫ using I
  have RMDfin := ZF.finite_product_l I Z hw hRep MDfin hRMD
  obtainₛ B0,hB0 := ⟪one × D⟫ using I
  have B0fin := ZF.finite_product_l I Z hw onefin hD hB0
  obtainₛ B1,hB1 := ⟪Tag × RMD⟫ using I
  have B1fin := ZF.finite_product_l I Z hw Kfin RMDfin hB1
  obtainₛ B,hB := ⟪B0 ∪ B1⟫
  refine ⟨B,ZF.finite_union_l I Z hw B0fin B1fin hB,?_⟩
  intro T H S S₂ Y Lrel hpart hT exist swap
  obtain ⟨n,h,E,P,g,hn,hh,hE,hP,hg,gr⟩ := choose_enum_records Z hw hpart hT exist
  obtainₛ q,hq,read := ⟪x ∈ T ↦ l ∈ B | SquareComponentLabel_d(d,D,S,S₂,h,g,zero,one,x,l)⟫ using I
  case total =>
    intro x hx
    by_cases hxD : M.mem x D
    · obtain ⟨l,hl⟩ := I.total zero x
      exact ⟨l,Or.inl ⟨hxD,hl⟩⟩
    · obtain ⟨C,hCH,hxC,_⟩ := hpart.2.2 x hx hxD
      obtain ⟨j,hj,hjC⟩ := hh.2 C hCH
      obtain ⟨p,hp,hjp⟩ := hg.2.2 j hj
      obtain ⟨C',s,r,hjC',hcode,hs,hrel⟩ := gr j p hjp
      have eq := hh.1.1.1.2 j C C' hjC hjC'
      subst C'
      obtain ⟨i,hi,hix⟩ := hs.2 x hxC
      obtainₛ J,hJ := ⟪i ∈ d | ∃ y∈S, ⟨i,y⟩[_] ∈ s⟫ using I
      obtainₛ K,hK := ⟪i ∈ d | ∃ y∈S₂, ⟨i,y⟩[_] ∈ s⟫ using I
      obtain ⟨a,ha⟩ := I.total J K
      obtain ⟨b,hb⟩ := I.total a i
      obtain ⟨c,hc⟩ := I.total r b
      obtain ⟨l,hl⟩ := I.total one c
      exact ⟨l,Or.inr ⟨hxD,j,C,p,s,r,i,J,K,a,b,c,hjC,hxC,hjp,hcode,hix,hJ,hK,ha,hb,hc,hl⟩⟩
  case unique =>
    intro x hx l l' hl hl'
    rcases hl with ⟨hxD,hc⟩ | ⟨hxD,j,C,p,s,r,i,J,K,a,b,c,hjC,hxC,hjp,hcode,hix,hJ,hK,ha,hb,hc,hl⟩ <;>
      rcases hl' with ⟨hxD',hc'⟩ | ⟨hxD',j',C',p',s',r',i',J',K',a',b',c',hjC',hxC',hjp',hcode',hi'x,hJ',hK',ha',hb',hc',hl'⟩
    · exact I.unique hc hc'
    · exact (hxD' hxD).elim
    · exact (hxD hxD').elim
    · have Cmem := hh.1.1.output_mem_of_pairMember hjC
      have C'mem := hh.1.1.output_mem_of_pairMember hjC'
      obtain ⟨V,hV,hxV,uniq⟩ := hpart.2.2 x hx hxD
      have C_eq := (uniq C Cmem hxC).symm.trans (uniq C' C'mem hxC')
      subst C'
      have j_eq := hh.1.2 j j' C hjC hjC'
      subst j'
      have p_eq := hg.1.2 j p p' hjp hjp'
      subst p'
      obtain ⟨rfl,rfl⟩ := I.injective hcode hcode'
      obtain ⟨L,u,v,hjL,hcode'',hu,hRel⟩ := gr j p hjp
      obtain ⟨rfl,rfl⟩ := I.injective hcode hcode''
      have i_eq := hu.1.2 i i' x hix hi'x
      subst i'
      have J_eq := Z.1.eq_of_same_members J J' (fun k => (hJ k).trans (hJ' k).symm)
      subst J'
      have K_eq := Z.1.eq_of_same_members K K' (fun k => (hK k).trans (hK' k).symm)
      subst K'
      have a_eq := I.unique ha ha'
      subst a'
      have b_eq := I.unique hb hb'
      subst b'
      have c_eq := I.unique hc hc'
      subst c'
      exact I.unique hl hl'
  case bound =>
    intro x l hx hl
    rcases hl with ⟨hxD,hcode⟩ | ⟨hxD,j,C,p,s,r,i,J,K,a,b,c,hjC,hxC,hjp,hcode,hix,hJ,hK,ha,hb,hc,hl⟩
    · exact (hB l).mpr (Or.inl ((hB0 l).mpr ⟨zero,(hone zero).mpr rfl,x,hxD,hcode⟩))
    · obtain ⟨L,u,v,hjL,hcode',hu,hrel⟩ := gr j p hjp
      obtain ⟨rfl,rfl⟩ := I.injective hcode hcode'
      obtain ⟨s',hs',r',hr',hcode''⟩ := (hP p).mp (hg.output_mem_of_pairMember hjp)
      obtain ⟨rfl,rfl⟩ := I.injective hcode hcode''
      have hi := hu.1.1.input_mem_of_pairMember hix
      have hJMsk := (hMsk J).mpr (fun k hk => ((hJ k).mp hk).1)
      have hKMsk := (hMsk K).mpr (fun k hk => ((hK k).mp hk).1)
      have haMsk2 := (hMsk2 a).mpr ⟨J,hJMsk,K,hKMsk,ha⟩
      have hbMD := (hMD b).mpr ⟨a,haMsk2,i,hi,hb⟩
      have hcRMD := (hRMD c).mpr ⟨r,hr',b,hbMD,hc⟩
      exact (hB l).mpr (Or.inr ((hB1 l).mpr ⟨one,(hTag one).mpr rfl,c,hcRMD,hl⟩))
  refine ⟨q,hq,?_⟩
  intro W hW x y l hx hy
  obtain ⟨hxT,hxL⟩ := (read x l).mp hx
  obtain ⟨hyT,hyL⟩ := (read y l).mp hy
  rcases hxL with ⟨hxD,hcx⟩ | ⟨hxD,j,C,p,s,r,i,J,K,a,b,c,hjC,hxC,hjp,hcode,hix,hJ,hK,ha,hb,hc,hl⟩ <;>
    rcases hyL with ⟨hyD,hcy⟩ | ⟨hyD,j',C',p',s',r',i',J',K',a',b',c',hjC',hyC',hjp',hcode',hi'y,hJ',hK',ha',hb',hc',hl'⟩
  · exact (I.injective hcx hcy).2 ▸ Iff.rfl
  · exact (noEq (I.injective hcx hl').1).elim
  · exact (noEq (I.injective hcy hl).1).elim
  · obtain ⟨_,rfl⟩ := I.injective hl hl'
    obtain ⟨rfl,rfl⟩ := I.injective hc hc'
    obtain ⟨rfl,rfl⟩ := I.injective hb hb'
    obtain ⟨rfl,rfl⟩ := I.injective ha ha'
    obtain ⟨L,u,v,hjL,hcode'',hu,hrel⟩ := gr j p hjp
    obtain ⟨rfl,rfl⟩ := I.injective hcode hcode''
    obtain ⟨L',u',v',hjL',hcode''',hu',hrel'⟩ := gr j' p' hjp'
    obtain ⟨rfl,rfl⟩ := I.injective hcode' hcode'''
    have C_eq := hh.1.1.1.2 j C L hjC hjL
    have C'_eq := hh.1.1.1.2 j' C' L' hjC' hjL'
    subst L
    subst L'
    by_cases eq : C=C'
    · subst C'
      have jeq := hh.1.2 j j' C hjC hjC'
      subst j'
      have peq := hg.1.2 j p p' hjp hjp'
      subst p'
      have sameS := (I.injective hcode hcode').1
      subst s'
      exact (hu.1.1.1.2 i x y hix hi'y) ▸ Iff.rfl
    · have maskEq : ∀ k a b, M.PairMember I k a s → M.PairMember I k b s' → (M.mem a S ↔ M.mem b S) := by
        intro k a b hka hkb
        constructor
        · intro ha
          have kJ := (hJ k).mpr ⟨hu.1.1.input_mem_of_pairMember hka,a,ha,hka⟩
          obtain ⟨_,b',hb',hkb'⟩ := (hJ' k).mp kJ
          exact hu'.1.1.1.2 k b' b hkb' hkb ▸ hb'
        · intro hb'
          have kJ := (hJ' k).mpr ⟨hu'.1.1.input_mem_of_pairMember hkb,b,hb',hkb⟩
          obtain ⟨_,a',ha',hka'⟩ := (hJ k).mp kJ
          exact hu.1.1.1.2 k a' a hka' hka ▸ ha'
      have maskEq₂ : ∀ k a b, M.PairMember I k a s → M.PairMember I k b s' → (M.mem a S₂ ↔ M.mem b S₂) := by
        intro k a b hka hkb
        constructor
        · intro ha
          have kK := (hK k).mpr ⟨hu.1.1.input_mem_of_pairMember hka,a,ha,hka⟩
          obtain ⟨_,b',hb',hkb'⟩ := (hK' k).mp kK
          exact hu'.1.1.1.2 k b' b hkb' hkb ▸ hb'
        · intro hb'
          have kK := (hK' k).mpr ⟨hu'.1.1.input_mem_of_pairMember hkb,b,hb',hkb⟩
          obtain ⟨_,a',ha',hka'⟩ := (hK k).mp kK
          exact hu.1.1.1.2 k a' a hka' hka ▸ ha'
      obtain ⟨u,huE,v,hvRep,hcode''''⟩ := (hP p).mp (hg.output_mem_of_pairMember hjp)
      obtain ⟨rfl,rfl⟩ := I.injective hcode hcode''''
      exact swap C C' s s' r (hh.1.1.output_mem_of_pairMember hjC) (hh.1.1.output_mem_of_pairMember hjC') eq
        hu hu' hvRep hrel hrel' maskEq maskEq₂ W hW i x y hix hi'y

end HuMaoShen

#print axioms HuMaoShen.fixed_square_component_label_carrier
