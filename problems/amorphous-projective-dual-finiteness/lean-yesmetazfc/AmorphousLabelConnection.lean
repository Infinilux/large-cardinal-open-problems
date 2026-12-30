import AmorphousLabels

/-! Connect the maximum-type base and literal swaps to the actual
finite label carrier. All sets and maps are internal to arbitrary ZF. -/
namespace HuMaoShen
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

theorem component_partition {ω A P z O D T : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A)
    (hz : ∀ x, ¬ M.mem x z) (hO : Closure_d Z ω A P z O)
    (hcD : Closure_d Z ω A P D D) (hcT : Closure_d Z ω A P T T)
    (hOD : M.MemberSubset O D) (hDT : M.MemberSubset D T) (hTA : M.MemberSubset T A) :
    ∃ H, OutsidePartition_d D T H ∧ ∀ C, M.mem C H → Component_d Z ω A P O C := by
  obtainₛ F,hF := ⟪𝒫(T)⟫
  obtainₛ H,hH := ⟪C∈F | component_sat_l(ω,A,P,O,C) ∧ ∀ x∈C, x∉D⟫ using I
  refine ⟨H,⟨hDT,?_,?_⟩,fun C hC => ((hH C).mp hC).2.1⟩
  · intro C hC
    obtain ⟨hCF,⟨a,ha⟩,hCD⟩ := (hH C).mp hC
    exact ⟨(hF C).mp hCF,⟨a,(component_finite Z hw hA ha).2.2,(component_finite Z hw hA ha).2.2⟩,hCD⟩
  · intro x hx hxD
    obtain ⟨C,hC⟩ := component_exists Z (hTA x hx) (fun h => hxD (hOD x h))
    have hxC := (component_finite Z hw hA hC).2.2
    have hCT := component_meets_closed Z hw hA hAo hz hO hcT ⟨x,hC⟩ hx hxC
    have hCD : ∀ y, M.mem y C → ¬ M.mem y D := fun y hy h => hxD
      (component_meets_closed Z hw hA hAo hz hO hcD ⟨x,hC⟩ h hy x hxC)
    have hCH := (hH C).mpr ⟨(hF C).mpr hCT,⟨x,hC⟩,hCD⟩
    refine ⟨C,hCH,hxC,fun C' hC' hxC' => ?_⟩
    exact (component_disjoint Z hw hA hAo hz hO ⟨x,hC⟩ ((hH C').mp hC').2.1).elim id
      (fun h => False.elim (h x hxC hxC'))

theorem literal_swap_invariant {ω P T S C C' d u v e : M.Domain}
    (he : PE_d Z ω P e T T) (hu : M.IsSetBijectionFromTo I u d C)
    (hv : M.IsSetBijectionFromTo I v d C')
    (hfix : ∀ x, M.mem x T → ¬ M.mem x C → ¬ M.mem x C' → M.PairMember I x x e)
    (hswap : ∀ i x y, M.PairMember I i x u → M.PairMember I i y v →
      M.PairMember I x y e ∧ M.PairMember I y x e)
    (hmask : ∀ i x y, M.PairMember I i x u → M.PairMember I i y v → (M.mem x S ↔ M.mem y S)) :
    ∀ x y, M.PairMember I x y e → (M.mem x S ↔ M.mem y S) := by
  intro x y hxy
  classical
  by_cases hx : M.mem x C
  · obtain ⟨i,hi,hix⟩ := hu.2 x hx
    obtain ⟨y',_,hiy'⟩ := hv.1.1.2.2 i hi
    have eq := he.1.1.1.1.2 x y' y (hswap i x y' hix hiy').1 hxy
    exact eq ▸ hmask i x y' hix hiy'
  · by_cases hx' : M.mem x C'
    · obtain ⟨i,hi,hix⟩ := hv.2 x hx'
      obtain ⟨y',_,hiy'⟩ := hu.1.1.2.2 i hi
      have eq := he.1.1.1.1.2 x y' y (hswap i y' x hiy' hix).2 hxy
      exact eq ▸ (hmask i y' x hiy' hix).symm
    · have eq := he.1.1.1.1.2 x x y (hfix x (he.1.1.1.input_mem_of_pairMember hxy) hx hx') hxy
      exact eq ▸ Iff.rfl

/-- Degenerate OD algebraic closure forces dually Dedekind finiteness of
the actual full power set. This is the new mathematical implication
needed for APAL Question 6.1. -/
theorem degenerate_surjective_injective {ω A P X f : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A) (hfo : Ob_d P f)
    (hX : M.IsPowerSetOf X A) (hf : M.IsSetFunctionFromTo I f X X)
    (onto : M.IsSetSurjectiveOnto I f X X) (hdeg : Degenerate_d Z ω A P) :
    M.IsSetInjective I f := by
  obtainₛ z,hz := ⟪∅[M]⟫
  have hzf := ZF.finite_empty_l I Z hw hz
  obtain ⟨O,hO,hOA,hOf⟩ := closure_exists Z hw hA hzf (P:=P)
  obtain ⟨O',hO',_,_⟩ := closure_exists Z hw hA hOf (P:=P)
  have e := closure_idempotent Z hw hAo hzf hOf hOA hO hO'
  subst O'
  obtain ⟨d,k,D,C₀,Rep,g,hd,all_enum,hk,hD,hDA,hOD,hcD,hC₀,hC₀D,hRep,hg,hmax⟩ :=
    maximal_base_exists Z hw hA hAo hdeg hz hO hOf hOA hO'
  obtain ⟨g',hg'⟩ := ZF.exists_inverseBijection Z I hg
  have hRepf : Finite_d I ω Rep := ⟨k,hk,g',hg'.1⟩
  obtain ⟨B,hB,label⟩ := fixed_component_label_carrier Z hw hd hD hRepf
  apply surjective_injective_from_enlarged_orbit_labels Z hw hA hAo hfo hX hf onto hB
  intro U R S C hU hR hS hC
  obtainₛ Q,hQ := ⟪D ∪ S⟫
  have hQ' : UnionEq_d D S Q := hQ
  have hQf := union_finite Z hw hD hS.2.1 hQ'
  have hQA : M.MemberSubset Q A := fun x hx => ((hQ x).mp hx).elim (hDA x) (hS.1 x)
  obtain ⟨T,hcT,hTA,hT⟩ := closure_exists Z hw hA hQf (P:=P)
  have hQT := closure_extensive Z hw hQf hQA hcT
  have hDT : M.MemberSubset D T := fun x hx => hQT x ((hQ x).mpr (Or.inl hx))
  have hST : M.MemberSubset S T := fun x hx => hQT x ((hQ x).mpr (Or.inr hx))
  have hCT := closure_mono Z (show M.MemberSubset S Q from fun x hx => (hQ x).mpr (Or.inr hx)) hC hcT
  obtain ⟨T',hcT',_,_⟩ := closure_exists Z hw hA hT (P:=P)
  have e := closure_idempotent Z hw hAo hQf hT hTA hcT hcT'
  subst T'
  have hWsub V W (hV : M.mem V R) (hW : FinitePart_d Z ω A V W) : M.MemberSubset W T :=
    fun x hx => hCT x (orbit_finite_parts_in_closure Z hw hA hAo hfo hX hf hU hS hC hR V W hV hW x hx)
  obtain ⟨H,hpart,hcomponents⟩ := component_partition Z hw hA hAo hz hO hcD hcT' hOD hDT hTA
  obtain ⟨F,hF⟩ := ZF.exists_functionSpace Z I d T
  obtainₛ FR,hFR := ⟪F × Rep⟫ using I
  obtainₛ L,hL := ⟪p∈FR | ∃ s r, kpair_sat_l(p,s,r) ∧ comptypeeq_sat_l(ω,P,D,d,s,r)⟫ using I
  have Lread s r : M.PairMember I s r L ↔ M.mem s F ∧ M.mem r Rep ∧ CompTypeEq_d Z ω P D d s r := by
    constructor
    · rintro ⟨p,hp,hpL⟩
      obtain ⟨hFRp,s',r',hp',ht⟩ := (hL p).mp hpL
      obtain ⟨s'',hs'',r'',hr'',hp''⟩ := (hFR p).mp hFRp
      obtain ⟨es,er⟩ := I.injective hp hp'
      obtain ⟨es',er'⟩ := I.injective hp hp''
      subst s'; subst r'; subst s''; subst r''
      exact ⟨hs'',hr'',ht⟩
    · rintro ⟨hs,hr,ht⟩
      obtain ⟨p,hp⟩ := I.total s r
      exact ⟨p,hp,(hL p).mpr ⟨(hFR p).mpr ⟨s,hs,r,hr,hp⟩,s,r,hp,ht⟩⟩
  have ex : ∀ C', M.mem C' H → ∃ s r, M.IsSetBijectionFromTo I s d C' ∧
      M.mem r Rep ∧ M.PairMember I s r L := by
    intro C' hC'
    obtain ⟨s,hs⟩ := all_enum C' (hcomponents C' hC')
    obtain ⟨r,hr,ht⟩ := maximal_rep_covers Z hw hA hAo hdeg hz hO hk hD hDA hOD hcD hC₀ hC₀D hRep hg hmax
      (hcomponents C' hC') (hpart.2.1 C' hC').2.2 hs
    exact ⟨s,r,hs,hr,(Lread s r).mpr ⟨(hF s).mpr (enum_into Z hs (hpart.2.1 C' hC').1),hr,ht⟩⟩
  have swaps : ∀ C₁ C₂ s t r, M.mem C₁ H → M.mem C₂ H → C₁≠C₂ →
      M.IsSetBijectionFromTo I s d C₁ → M.IsSetBijectionFromTo I t d C₂ →
      M.mem r Rep → M.PairMember I s r L → M.PairMember I t r L →
      (∀ i x y, M.PairMember I i x s → M.PairMember I i y t → (M.mem x S ↔ M.mem y S)) →
      ∀ V, M.mem V R → ∀ W, FinitePart_d Z ω A V W →
        ∀ i x y, M.PairMember I i x s → M.PairMember I i y t → (M.mem x W ↔ M.mem y W) := by
    intro C₁ C₂ s t r hC₁ hC₂ hne hs ht hr hsr htr hmask V hV W hW i x y hix hiy
    have hst := comp_type_trans Z ((Lread s r).mp hsr).2.2 (comp_type_symm Z ((Lread t r).mp htr).2.2)
    obtain ⟨e,he,hfix,hswap⟩ := component_swap Z hw hA hAo hdeg hz hO hO' hk hD hDA hOD hcD hC₀ hC₀D
      hRep hg hmax hT hTA hcT' hDT (hcomponents C₁ hC₁) (hcomponents C₂ hC₂)
      (hpart.2.1 C₁ hC₁).1 (hpart.2.1 C₂ hC₂).1
      (hpart.2.1 C₁ hC₁).2.2 (hpart.2.1 C₂ hC₂).2.2 hne hs ht hst
    exact pe_preserves_finite_part Z hw hA hAo hfo hX hf hU hS hR hV hW hT hTA hST (hWsub V W hV hW)
      he (literal_swap_invariant Z he hs ht hfix hswap hmask) x y (hswap i x y hix hiy).1
  obtain ⟨q,hq,hinv⟩ := label A T H S R L hpart hT ex swaps
  exact ⟨T,q,hCT,hq,hinv⟩

#print axioms degenerate_surjective_injective
end HuMaoShen
