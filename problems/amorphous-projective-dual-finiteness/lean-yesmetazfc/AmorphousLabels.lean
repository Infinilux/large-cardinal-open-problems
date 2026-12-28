import AmorphousOrbitPE
import YesMetaZFC.SetTheory.Card.FiniteChoice

/-! A model-owned finite label set for the component compression argument.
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

set_predicate OutsidePartition_d / outsidepartition_m (D T H) in M using Z.1 :=
  ⟪D ⊆ T ∧ (∀ C∈H, C ⊆ T ∧ (∃ x∈C, x∈C) ∧ ∀ x∈C, x∉D) ∧
    ∀ x∈T, x∉D → ∃ C∈H, x∈C ∧ ∀ C'∈H, x∈C' → Formula.satisfies_extensionalEq_iff_eq(C,C')⟫

set_predicate EnumChoice_d / enumchoice_m (d h Lrel j p) in M using I :=
  ⟪∃ C s r, Formula.satisfies_orderedPairMem_iff(j,C,h) ∧ kpair_sat_l(p,s,r) ∧
    Formula.satisfies_isBijectionFromTo_iff(s,d,C) ∧ Formula.satisfies_orderedPairMem_iff(s,r,Lrel)⟫

set_predicate InputMask_d / inputmask_m (d S s J) in M using I :=
  ⟪∀ i, i∈J ↔ i∈d ∧ ∃ x∈S, Formula.satisfies_orderedPairMem_iff(i,x,s)⟫

set_predicate ComponentLabel_d / componentlabel_m (d D S h g zero one x l) in M using Z,I :=
  ⟪(x∈D ∧ kpair_sat_l(l,zero,x)) ∨
    (x∉D ∧ ∃ j C p s r i J b c, Formula.satisfies_orderedPairMem_iff(j,C,h) ∧ x∈C ∧
      Formula.satisfies_orderedPairMem_iff(j,p,g) ∧ kpair_sat_l(p,s,r) ∧
      Formula.satisfies_orderedPairMem_iff(i,x,s) ∧ inputmask_sat_l(d,S,s,J) ∧
      kpair_sat_l(b,J,i) ∧ kpair_sat_l(c,r,b) ∧ kpair_sat_l(l,one,c))⟫

/-- For every component choose a length-d enumeration and a related
representative in the fixed finite set Rep, as one actual finite choice
function on an ordinal enumeration of the component partition. -/
theorem choose_enum_records {ω d D T H Rep Lrel : M.Domain}
    (hw : M.IsOmega ω) (hpart : OutsidePartition_d D T H) (hT : Finite_d I ω T)
    (exist : ∀ C, M.mem C H → ∃ s r, M.IsSetBijectionFromTo I s d C ∧ M.mem r Rep ∧ M.PairMember I s r Lrel) :
    ∃ n h E P g, M.mem n ω ∧ M.IsSetBijectionFromTo I h n H ∧ M.IsFunctionSpace I E d T ∧
      M.IsCartesianProduct I P E Rep ∧ M.IsSetFunctionFromTo I g n P ∧
      ∀ j p, M.PairMember I j p g → EnumChoice_d Z d h Lrel j p := by
  obtainₛ Q,hQ := ⟪𝒫(T)⟫
  have Hfin := ZF.finite_subset_l I Z (ZF.finite_power_l Z I hw hT hQ)
    (fun C hc => (hQ C).mpr (hpart.2.1 C hc).1)
  obtain ⟨n,h,hn,hh⟩ := finite_enum Z hw Hfin
  obtain ⟨E,hE⟩ := ZF.exists_functionSpace Z I d T
  obtainₛ P,hP := ⟪E × Rep⟫ using I
  let φ : BinarySchema 3 := {code := closedₛ enumchoice_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ := ((⟨fun _ => d,fun _ => d⟩ : Env M 1).push h).push Lrel
  have sat j p : φ.denote ρ j p ↔ EnumChoice_d Z d h Lrel j p := readₛ enumchoice_sat_l Z Z.1 ..
  obtain ⟨g,hg,gread⟩ := ZF.finite_uniformize_l I Z hw hn φ ρ (Y := P) (by
    intro j hj
    obtain ⟨C,hC,hjC⟩ := hh.1.1.2.2 j hj
    obtain ⟨s,r,hs,hr,hrel⟩ := exist C hC
    have hsT : M.IsSetFunctionFromTo I s d T :=
      ⟨hs.1.1.1,hs.1.1.2.1,fun i hi => (hs.1.1.2.2 i hi).imp fun x hx => ⟨(hpart.2.1 C hC).1 x hx.1,hx.2⟩⟩
    obtain ⟨p,hp⟩ := I.total s r
    exact ⟨p,(hP p).mpr ⟨s,(hE s).mpr hsT,r,hr,hp⟩,(sat j p).mpr ⟨C,s,r,hjC,hp,hs,hrel⟩⟩)
  exact ⟨n,h,E,P,g,hn,hh,hE,hP,hg,fun j p hjp => (sat j p).mp (gread j p hjp)⟩

/-- Build the fixed carrier once. For every input and finite enlarged
closure T, its components outside D can then be labelled by a point
of D, or a type representative, a subset of d (the input mask), and
a position in d. The relation Lrel is a literal set of ordered pairs of
enumerations and representatives; a concrete caller constructs it by
separation using its component-type equivalence formula. -/
theorem fixed_component_label_carrier {ω d D Rep : M.Domain}
    (hw : M.IsOmega ω) (hd : M.mem d ω) (hD : Finite_d I ω D) (hRep : Finite_d I ω Rep) :
    ∃ B, Finite_d I ω B ∧
      ∀ A T H S R Lrel, OutsidePartition_d D T H → Finite_d I ω T →
        (∀ C, M.mem C H → ∃ s r, M.IsSetBijectionFromTo I s d C ∧ M.mem r Rep ∧ M.PairMember I s r Lrel) →
        (∀ C C' s t r, M.mem C H → M.mem C' H → C≠C' →
          M.IsSetBijectionFromTo I s d C → M.IsSetBijectionFromTo I t d C' →
          M.mem r Rep → M.PairMember I s r Lrel → M.PairMember I t r Lrel →
          (∀ i x y, M.PairMember I i x s → M.PairMember I i y t → (M.mem x S ↔ M.mem y S)) →
          ∀ V, M.mem V R → ∀ W, FinitePart_d Z ω A V W →
            ∀ i x y, M.PairMember I i x s → M.PairMember I i y t → (M.mem x W ↔ M.mem y W)) →
        ∃ q, M.IsSetFunctionFromTo I q T B ∧
          ∀ V, M.mem V R → ∀ W, FinitePart_d Z ω A V W →
            ∀ x y l, M.PairMember I x l q → M.PairMember I y l q → (M.mem x W ↔ M.mem y W) := by
  obtainₛ zero,hzero := ⟪∅[M]⟫
  obtainₛ one,hone := ⟪{zero}⟫
  have noEq : zero ≠ one := fun eq => hzero zero (eq.symm ▸ (hone zero).mpr rfl)
  have onefin := ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw hzero)
    (fun x => (hone x).trans (or_iff_right (hzero x)).symm)
  obtainₛ K,hK := ⟪{one}⟫
  have Kfin := ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw hzero)
    (fun x => (hK x).trans (or_iff_right (hzero x)).symm)
  have dfin : Finite_d I ω d := ⟨d,hd,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  obtainₛ Msk,hMsk := ⟪𝒫(d)⟫
  have Mskfin := ZF.finite_power_l Z I hw dfin hMsk
  obtainₛ MD,hMD := ⟪Msk × d⟫ using I
  have MDfin := ZF.finite_product_l I Z hw Mskfin dfin hMD
  obtainₛ RMD,hRMD := ⟪Rep × MD⟫ using I
  have RMDfin := ZF.finite_product_l I Z hw hRep MDfin hRMD
  obtainₛ B0,hB0 := ⟪one × D⟫ using I
  have B0fin := ZF.finite_product_l I Z hw onefin hD hB0
  obtainₛ B1,hB1 := ⟪K × RMD⟫ using I
  have B1fin := ZF.finite_product_l I Z hw Kfin RMDfin hB1
  obtainₛ B,hB := ⟪B0 ∪ B1⟫
  refine ⟨B,ZF.finite_union_l I Z hw B0fin B1fin hB,?_⟩
  intro A T H S R Lrel hpart hT exist swap
  obtain ⟨n,h,E,P,g,hn,hh,hE,hP,hg,gr⟩ := choose_enum_records Z hw hpart hT exist
  obtainₛ q,hq,read := ⟪x ∈ T ↦ l ∈ B | ComponentLabel_d(d,D,S,h,g,zero,one,x,l)⟫ using I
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
      obtain ⟨b,hb⟩ := I.total J i
      obtain ⟨c,hc⟩ := I.total r b
      obtain ⟨l,hl⟩ := I.total one c
      exact ⟨l,Or.inr ⟨hxD,j,C,p,s,r,i,J,b,c,hjC,hxC,hjp,hcode,hix,hJ,hb,hc,hl⟩⟩
  case unique =>
    intro x hx l l' hl hl'
    rcases hl with ⟨hxD,hc⟩ | ⟨hxD,j,C,p,s,r,i,J,b,c,hjC,hxC,hjp,hcode,hix,hJ,hb,hc,hl⟩ <;>
      rcases hl' with ⟨hxD',hc'⟩ | ⟨hxD',j',C',p',s',r',i',J',b',c',hjC',hxC',hjp',hcode',hi'x,hJ',hb',hc',hl'⟩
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
      have b_eq := I.unique hb hb'
      subst b'
      have c_eq := I.unique hc hc'
      subst c'
      exact I.unique hl hl'
  case bound =>
    intro x l hx hl
    rcases hl with ⟨hxD,hcode⟩ | ⟨hxD,j,C,p,s,r,i,J,b,c,hjC,hxC,hjp,hcode,hix,hJ,hb,hc,hl⟩
    · exact (hB l).mpr (Or.inl ((hB0 l).mpr ⟨zero,(hone zero).mpr rfl,x,hxD,hcode⟩))
    · obtain ⟨L,u,v,hjL,hcode',hu,hrel⟩ := gr j p hjp
      obtain ⟨rfl,rfl⟩ := I.injective hcode hcode'
      obtain ⟨s',hs',r',hr',hcode''⟩ := (hP p).mp (hg.output_mem_of_pairMember hjp)
      obtain ⟨rfl,rfl⟩ := I.injective hcode hcode''
      have hi := hu.1.1.input_mem_of_pairMember hix
      have hJMsk := (hMsk J).mpr (fun k hk => ((hJ k).mp hk).1)
      have hbMD := (hMD b).mpr ⟨J,hJMsk,i,hi,hb⟩
      have hcRMD := (hRMD c).mpr ⟨r,hr',b,hbMD,hc⟩
      exact (hB l).mpr (Or.inr ((hB1 l).mpr ⟨one,(hK one).mpr rfl,c,hcRMD,hl⟩))
  refine ⟨q,hq,?_⟩
  intro V hV W hW x y l hx hy
  obtain ⟨hxT,hxL⟩ := (read x l).mp hx
  obtain ⟨hyT,hyL⟩ := (read y l).mp hy
  rcases hxL with ⟨hxD,hcx⟩ | ⟨hxD,j,C,p,s,r,i,J,b,c,hjC,hxC,hjp,hcode,hix,hJ,hb,hc,hl⟩ <;>
    rcases hyL with ⟨hyD,hcy⟩ | ⟨hyD,j',C',p',s',r',i',J',b',c',hjC',hyC',hjp',hcode',hi'y,hJ',hb',hc',hl'⟩
  · exact (I.injective hcx hcy).2 ▸ Iff.rfl
  · exact (noEq (I.injective hcx hl').1).elim
  · exact (noEq (I.injective hcy hl).1).elim
  · obtain ⟨_,rfl⟩ := I.injective hl hl'
    obtain ⟨rfl,rfl⟩ := I.injective hc hc'
    obtain ⟨rfl,rfl⟩ := I.injective hb hb'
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
      obtain ⟨u,huE,v,hvRep,hcode''''⟩ := (hP p).mp (hg.output_mem_of_pairMember hjp)
      obtain ⟨rfl,rfl⟩ := I.injective hcode hcode''''
      exact swap C C' s s' r (hh.1.1.output_mem_of_pairMember hjC) (hh.1.1.output_mem_of_pairMember hjC') eq
        hu hu' hvRep hrel hrel' maskEq V hV W hW i x y hix hi'y

end HuMaoShen

#print axioms HuMaoShen.choose_enum_records
#print axioms HuMaoShen.fixed_component_label_carrier
