import AmorphousSquareBound
import AmorphousConclusion

/-! Connect the maximum-type base and simultaneous two-mask swaps to
the square orbit bound. All sets and maps are internal to arbitrary ZF. -/
namespace HuMaoShen
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

theorem degenerate_square_surjective_injective {ω A P X Y f : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A) (hfo : Ob_d P f) (hYo : Ob_d P Y)
    (hX : M.IsPowerSetOf X A) (hY : M.IsCartesianProduct I Y X X) (hf : M.IsSetFunctionFromTo I f Y Y)
    (onto : M.IsSetSurjectiveOnto I f Y Y) (hdeg : Degenerate_d Z ω A P) :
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
  obtain ⟨B,hB,label⟩ := fixed_square_component_label_carrier Z hw hd hD hRepf
  apply surjective_injective_from_square_orbit_labels Z hw hA hX hY hf onto hB
  intro U R hU hR
  obtain ⟨U₁,hU₁,U₂,hU₂,hUcode⟩ := (hY U).mp hU
  obtain ⟨S₁,hS₁⟩ := finitePart_exists Z hA ((hX U₁).mp hU₁)
  obtain ⟨S₂,hS₂⟩ := finitePart_exists Z hA ((hX U₂).mp hU₂)
  obtainₛ S,hS := ⟪S₁ ∪ S₂⟫
  have hSf := union_finite Z hw hS₁.2.1 hS₂.2.1 hS
  have hSA : M.MemberSubset S A := fun x hx => ((hS x).mp hx).elim (hS₁.1 x) (hS₂.1 x)
  obtainₛ Q,hQ := ⟪D ∪ S⟫
  have hQf := union_finite Z hw hD hSf hQ
  have hQA : M.MemberSubset Q A := fun x hx => ((hQ x).mp hx).elim (hDA x) (hSA x)
  obtain ⟨T,hcT,hTA,hT⟩ := closure_exists Z hw hA hQf (P:=P)
  have hQT := closure_extensive Z hw hQf hQA hcT
  have hDT : M.MemberSubset D T := fun x hx => hQT x ((hQ x).mpr (Or.inl hx))
  have hS₁Q : M.MemberSubset S₁ Q := fun x hx => (hQ x).mpr (Or.inr ((hS x).mpr (Or.inl hx)))
  have hS₂Q : M.MemberSubset S₂ Q := fun x hx => (hQ x).mpr (Or.inr ((hS x).mpr (Or.inr hx)))
  have hS₁T : M.MemberSubset S₁ T := fun x hx => hQT x (hS₁Q x hx)
  have hS₂T : M.MemberSubset S₂ T := fun x hx => hQT x (hS₂Q x hx)
  obtain ⟨T',hcT',_,_⟩ := closure_exists Z hw hA hT (P:=P)
  have e := closure_idempotent Z hw hAo hQf hT hTA hcT hcT'
  subst T'
  have hWsub := square_orbit_part_in_closure Z hw hAo hfo hYo hX hY hf hU hUcode
    hS₁ hS₂ hQf hS₁Q hS₂Q hcT hR
  obtainₛ Parts,hParts := ⟪W∈X | squareorbitpart_sat_l(ω,A,R,W)⟫ using I
  have parts W : M.mem W Parts ↔ SquareOrbitPart_d Z ω A R W := by
    refine (hParts W).trans ⟨And.right,?_⟩
    intro h
    obtain ⟨V,hV,a,b,hcode,ha|hb⟩ := h
    · exact ⟨(hX W).mpr ha.1,V,hV,a,b,hcode,Or.inl ha⟩
    · exact ⟨(hX W).mpr hb.1,V,hV,a,b,hcode,Or.inr hb⟩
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
      (∀ i x y, M.PairMember I i x s → M.PairMember I i y t → (M.mem x S₁ ↔ M.mem y S₁)) →
      (∀ i x y, M.PairMember I i x s → M.PairMember I i y t → (M.mem x S₂ ↔ M.mem y S₂)) →
      ∀ W, M.mem W Parts →
        ∀ i x y, M.PairMember I i x s → M.PairMember I i y t → (M.mem x W ↔ M.mem y W) := by
    intro C₁ C₂ s t r hC₁ hC₂ hne hs ht hr hsr htr hmask₁ hmask₂ W hW i x y hix hiy
    have hst := comp_type_trans Z ((Lread s r).mp hsr).2.2 (comp_type_symm Z ((Lread t r).mp htr).2.2)
    obtain ⟨e,he,hfix,hswap⟩ := component_swap Z hw hA hAo hdeg hz hO hO' hk hD hDA hOD hcD hC₀ hC₀D
      hRep hg hmax hT hTA hcT' hDT (hcomponents C₁ hC₁) (hcomponents C₂ hC₂)
      (hpart.2.1 C₁ hC₁).1 (hpart.2.1 C₂ hC₂).1
      (hpart.2.1 C₁ hC₁).2.2 (hpart.2.1 C₂ hC₂).2.2 hne hs ht hst
    have hpartW := (parts W).mp hW
    exact pe_preserves_square_part Z hw hA hAo hfo hYo hX hY hf hU hUcode hS₁ hS₂ hR hpartW hT hTA
      hS₁T hS₂T (hWsub W hpartW) he
      (literal_swap_invariant Z he hs ht hfix hswap hmask₁)
      (literal_swap_invariant Z he hs ht hfix hswap hmask₂) x y (hswap i x y hix hiy).1
  obtain ⟨q,hq,hinv⟩ := label T H S₁ S₂ Parts L hpart hT ex swaps
  exact ⟨T,q,hq,hWsub,fun W hW => hinv W ((parts W).mpr hW)⟩

/-- The square of the full power set of a non-projective amorphous set
is dually Dedekind finite. No definability assumption on the surjection:
one actual parameter codes A, the chosen surjection, and its carrier. -/
theorem nonprojective_power_square_dually_dedekind_finite {ω A X Y : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A)
    (hX : M.IsPowerSetOf X A) (hY : M.IsCartesianProduct I Y X X)
    (hn : ¬ ProjectiveType_d Z ω A) : ¬ DuallyDedekindInfinite_d Z Y := by
  rintro ⟨f,hf,honto,hninj⟩
  obtain ⟨p,hp⟩ := I.total f Y
  obtain ⟨P,hP⟩ := I.total A p
  obtain ⟨hAo,hpo⟩ := ob_pair_components_l Z P (ob_parameter_l Z P) hP
  obtain ⟨hfo,hYo⟩ := ob_pair_components_l Z P hpo hp
  have hdeg := not_projective_implies_degenerate Z hw hA hAo hn
  exact hninj (degenerate_square_surjective_injective Z hw hA hAo hfo hYo hX hY hf honto hdeg)

/-- The new square implication needed for original question 6.2. -/
theorem projective_of_square_dually_dedekind_infinite {ω A X Y : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A)
    (hX : M.IsPowerSetOf X A) (hY : M.IsCartesianProduct I Y X X)
    (hinf : DuallyDedekindInfinite_d Z Y) : ProjectiveType_d Z ω A :=
  Classical.byContradiction (fun hn =>
    nonprojective_power_square_dually_dedekind_finite Z hw hA hX hY hn hinf)

end HuMaoShen

#print axioms HuMaoShen.degenerate_square_surjective_injective
#print axioms HuMaoShen.nonprojective_power_square_dually_dedekind_finite
#print axioms HuMaoShen.projective_of_square_dually_dedekind_infinite
