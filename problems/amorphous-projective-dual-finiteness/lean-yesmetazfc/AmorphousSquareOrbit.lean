import AmorphousSquareLabels

/-! Joint finite support and partial-elementarity invariance for actual
ordered pairs of subsets. Both input finite parts are named by masks on
one common enumeration. -/
namespace HuMaoShen
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate SquareCoordinate_d / squarecoordinate_m (flag V U) in M using Z.1,I :=
  ⟪∃ V₁ V₂, kpair_sat_l(V,V₁,V₂) ∧
    ((Formula.satisfies_isEmpty_iff(flag) ∧ Formula.satisfies_extensionalEq_iff_eq(U,V₁)) ∨
      ((∃ v∈flag,v∈flag) ∧ Formula.satisfies_extensionalEq_iff_eq(U,V₂)))⟫

set_predicate SquareOrbitPart_d / squareorbitpart_m (ω A R W) in M using Z,I :=
  ⟪∃ V∈R, ∃ V₁ V₂, kpair_sat_l(V,V₁,V₂) ∧
    (FinitePart_d(ω,A,V₁,W) ∨ FinitePart_d(ω,A,V₂,W))⟫

set_predicate SquareOrbitAssertion_d / squareorbitassertion_m (ω A Y f m J₁ J₂ K flag₁ flag₂ sel s) in M using Z,I :=
  ⟪∃ S₁ S₂ U₁ U₂ U V V₀ W g,
    MaskRange_d(J₁,s,S₁) ∧ MaskRange_d(J₂,s,S₂) ∧
    InputRepresented_d(A,flag₁,S₁,U₁) ∧ InputRepresented_d(A,flag₂,S₂,U₂) ∧
    kpair_sat_l(U,U₁,U₂) ∧ U∈Y ∧ Orbit_d(ω,Y,f,U,g) ∧
    Formula.satisfies_orderedPairMem_iff(m,V,g) ∧
    squarecoordinate_sat_l(sel,V,V₀) ∧ MaskRange_d(K,s,W) ∧ FinitePart_d(ω,A,V₀,W)⟫

theorem square_coordinate_unique {flag V U U' : M.Domain}
    (h : SquareCoordinate_d flag V U) (h' : SquareCoordinate_d flag V U') : U=U' := by
  obtain ⟨a,b,hcode,hc⟩ := h
  obtain ⟨a',b',hcode',hc'⟩ := h'
  obtain ⟨rfl,rfl⟩ := I.injective hcode hcode'
  rcases hc with ⟨he,eq⟩ | ⟨hn,eq⟩ <;> rcases hc' with ⟨he',eq'⟩ | ⟨hn',eq'⟩
  · exact eq.trans eq'.symm
  · obtain ⟨v,hv,_⟩ := hn'
    exact (he v hv).elim
  · obtain ⟨v,hv,_⟩ := hn
    exact (he' v hv).elim
  · exact eq.trans eq'.symm

theorem square_components_mem {X Y V a b : M.Domain}
    (hY : M.IsCartesianProduct I Y X X) (hV : M.mem V Y) (hcode : I.Codes V a b) :
    M.mem a X ∧ M.mem b X := by
  obtain ⟨a',ha',b',hb',hc⟩ := (hY V).mp hV
  obtain ⟨rfl,rfl⟩ := I.injective hc hcode
  exact ⟨ha',hb'⟩

theorem square_coordinate_mem {X Y flag V U : M.Domain}
    (hY : M.IsCartesianProduct I Y X X) (hV : M.mem V Y) (hc : SquareCoordinate_d flag V U) :
    M.mem U X := by
  obtain ⟨a,b,hcode,sel⟩ := hc
  obtain ⟨ha,hb⟩ := square_components_mem Z hY hV hcode
  exact sel.elim (fun h => h.2.symm ▸ ha) (fun h => h.2.symm ▸ hb)

theorem square_part_select {ω A P R W : M.Domain}
    (hw : M.IsOmega ω) (hW : SquareOrbitPart_d Z ω A R W) :
    ∃ V V₀ flag, M.mem V R ∧ Ob_d P flag ∧ SquareCoordinate_d flag V V₀ ∧ FinitePart_d Z ω A V₀ W := by
  obtain ⟨V,hV,a,b,hcode,hW⟩ := hW
  rcases hW with hW|hW
  · obtain ⟨zero,hzero,_⟩ := hw.1.1
    exact ⟨V,a,zero,hV,ob_ordinal_l Z P (Structure.IsOrdinal.of_no_members hzero),⟨a,b,hcode,Or.inl ⟨hzero,rfl⟩⟩,hW⟩
  · obtain ⟨one,hone,honeω⟩ := hw.exists_ordinalOne_mem
    obtain ⟨zero,_,hsucc⟩ := hone
    exact ⟨V,b,one,hV,ob_ordinal_l Z P ((hw.isOrdinal (ZF.modelsKP Z)).mem honeω),
      ⟨a,b,hcode,Or.inr ⟨⟨zero,hsucc.predecessor_mem,hsucc.predecessor_mem⟩,rfl⟩⟩,hW⟩

theorem ob_mask_range {P J s S : M.Domain} (hJ : Ob_d P J) (hs : Ob_d P s)
    (hS : MaskRange_d Z J s S) : Ob_d P S := by
  let φ : UnarySchema 2 := {code := closedₛ maskrange_m (.bound 2) (.bound 1) .newest}
  let ρ := (⟨fun _ => J,fun _ => J⟩ : Env M 1).push s
  refine ob_closed_l Z P φ ρ (Fin.cases hs (fun _ => hJ)) (fun T => ?_)
  have hh : φ.denote ρ T ↔ MaskRange_d Z J s T := readₛ maskrange_sat_l Z ..
  exact hh.trans ⟨fun h => mask_unique Z h hS,fun eq => eq.symm ▸ hS⟩

/-- Every output coordinate's finite part lies in the closure of the
union of both input finite parts. -/
theorem square_orbit_part_in_closure {ω A P X Y f U U₁ U₂ S₁ S₂ S C R : M.Domain}
    (hw : M.IsOmega ω) (hAo : Ob_d P A) (hfo : Ob_d P f) (hYo : Ob_d P Y)
    (hX : M.IsPowerSetOf X A) (hY : M.IsCartesianProduct I Y X X)
    (hf : M.IsSetFunctionFromTo I f Y Y) (hU : M.mem U Y) (hcode : I.Codes U U₁ U₂)
    (hS₁ : FinitePart_d Z ω A U₁ S₁) (hS₂ : FinitePart_d Z ω A U₂ S₂)
    (hS : Finite_d I ω S) (hS₁S : M.MemberSubset S₁ S) (hS₂S : M.MemberSubset S₂ S)
    (hC : Closure_d Z ω A P S C) (hR : OrbitRange_d Z ω Y f U R) :
    ∀ W, SquareOrbitPart_d Z ω A R W → M.MemberSubset W C := by
  obtain ⟨n,s,hn,hs⟩ := finite_enum Z hw hS
  obtain ⟨p,hp⟩ := I.total P s
  obtain ⟨hPo,hso⟩ := ob_pair_components_l Z p (ob_parameter_l Z p) hp
  have hAop := ob_trans_l Z hPo hAo
  have hfop := ob_trans_l Z hPo hfo
  have hYop := ob_trans_l Z hPo hYo
  obtain ⟨J₁,hJ₁,hJ₁S⟩ := mask_exists Z hs hS₁S
  obtain ⟨J₂,hJ₂,hJ₂S⟩ := mask_exists Z hs hS₂S
  have hS₁o := ob_mask_range Z (mask_ob Z hw hn hJ₁) hso hJ₁S
  have hS₂o := ob_mask_range Z (mask_ob Z hw hn hJ₂) hso hJ₂S
  obtain ⟨hU₁,hU₂⟩ := square_components_mem Z hY hU hcode
  have hU₁o := represented_set_ob Z hAop ((hX U₁).mp hU₁) hS₁ hS₁o
  have hU₂o := represented_set_ob Z hAop ((hX U₂).mp hU₂) hS₂ hS₂o
  have hUo := ob_pair_l Z p hU₁o hU₂o hcode
  have hωo := ob_ordinal_l Z p (hw.isOrdinal (ZF.modelsKP Z))
  obtain ⟨g,hg,hR⟩ := hR
  have hgo := orbit_ob Z hw hωo hYop hfop hUo hf hg
  intro W hW x hx
  obtain ⟨V,hV,V₁,V₂,hVcode,hW⟩ := hW
  obtain ⟨i,hiV⟩ := (hR V).mp hV
  have hio := ob_ordinal_l Z p ((hw.isOrdinal (ZF.modelsKP Z)).mem (hg.1.input_mem_of_pairMember hiV))
  have hVo := ob_value Z hgo hio hg.1.1 hiV
  obtain ⟨hV₁o,hV₂o⟩ := ob_pair_components_l Z p hVo hVcode
  rcases hW with hW|hW
  · exact (hC x).mpr ((alg_enum_iff Z hw hn hs hp).mpr ⟨W,hW.1,hW.2.1,finitePart_ob Z hAop hV₁o hW,hx⟩)
  · exact (hC x).mpr ((alg_enum_iff Z hw hn hs hp).mpr ⟨W,hW.1,hW.2.1,finitePart_ob Z hAop hV₂o hW,hx⟩)

/-- A partial elementary permutation fixing both finite parts of the pair
input fixes every finite part of every pair output; the coordinate is
named by a fixed ordinal selector, so the two outputs cannot be confused. -/
theorem pe_preserves_square_part {ω A P X Y f U U₁ U₂ S₁ S₂ R T e W : M.Domain}
    (hw : M.IsOmega ω) (ha : Amorphous_d Z ω A) (hAo : Ob_d P A) (hfo : Ob_d P f) (hYo : Ob_d P Y)
    (hX : M.IsPowerSetOf X A) (hY : M.IsCartesianProduct I Y X X)
    (hf : M.IsSetFunctionFromTo I f Y Y)
    (hU : M.mem U Y) (hcode : I.Codes U U₁ U₂)
    (hS₁ : FinitePart_d Z ω A U₁ S₁) (hS₂ : FinitePart_d Z ω A U₂ S₂)
    (hR : OrbitRange_d Z ω Y f U R) (hW : SquareOrbitPart_d Z ω A R W)
    (hT : Finite_d I ω T) (hTA : M.MemberSubset T A)
    (hS₁T : M.MemberSubset S₁ T) (hS₂T : M.MemberSubset S₂ T) (hWT : M.MemberSubset W T)
    (he : PE_d Z ω P e T T)
    (inv₁ : ∀ x y, M.PairMember I x y e → (M.mem x S₁ ↔ M.mem y S₁))
    (inv₂ : ∀ x y, M.PairMember I x y e → (M.mem x S₂ ↔ M.mem y S₂)) :
    ∀ x y, M.PairMember I x y e → (M.mem x W ↔ M.mem y W) := by
  obtain ⟨V,V₀,sel,hV,hsel,hcoord,hW⟩ := square_part_select Z (P:=P) hw hW
  obtain ⟨n,s,hn,hs⟩ := finite_enum Z hw hT
  obtain ⟨t,ht,htread⟩ := ZF.exists_compositionFunction Z I hs.1.1 he.1.1.1
  have align : ∀ i x y, M.PairMember I i x s → M.PairMember I i y t → M.PairMember I x y e := by
    intro i x y hix hiy
    obtain ⟨_,x',hix',hxy⟩ := (htread i y).mp hiy
    exact hs.1.1.1.2 i x' x hix' hix ▸ hxy
  have stype := he.2 n hn s t hs.1.1 ht align
  obtain ⟨J₁,hJ₁,hJ₁S⟩ := mask_exists Z hs hS₁T
  obtain ⟨J₂,hJ₂,hJ₂S⟩ := mask_exists Z hs hS₂T
  obtain ⟨K,hK,hKW⟩ := mask_exists Z hs hWT
  obtain ⟨hU₁,hU₂⟩ := square_components_mem Z hY hU hcode
  obtain ⟨flag₁,hflag₁o,hflag₁⟩ := input_rep_exists Z (P:=P) hw ((hX U₁).mp hU₁) hS₁
  obtain ⟨flag₂,hflag₂o,hflag₂⟩ := input_rep_exists Z (P:=P) hw ((hX U₂).mp hU₂) hS₂
  obtain ⟨g,hg,hr⟩ := hR
  obtain ⟨m,hmV⟩ := (hr V).mp hV
  have hmo := ob_ordinal_l Z P ((hw.isOrdinal (ZF.modelsKP Z)).mem (hg.1.input_mem_of_pairMember hmV))
  have hωo := ob_ordinal_l Z P (hw.isOrdinal (ZF.modelsKP Z))
  have hJ₁o : Ob_d P J₁ := mask_ob Z hw hn hJ₁
  have hJ₂o : Ob_d P J₂ := mask_ob Z hw hn hJ₂
  have hKo : Ob_d P K := mask_ob Z hw hn hK
  obtain ⟨F,hF⟩ := ZF.exists_functionSpace Z I n A
  have hFo := ob_function_space Z (ob_ordinal_l Z P ((hw.isOrdinal (ZF.modelsKP Z)).mem hn)) hAo hF
  have hsA : M.IsSetFunctionFromTo I s n A := enum_into Z hs hTA
  have htA : M.IsSetFunctionFromTo I t n A :=
    ⟨ht.1,ht.2.1,fun i hi => (ht.2.2 i hi).imp fun x hx => ⟨hTA x hx.1,hx.2⟩⟩
  let φ : UnarySchema 11 := {code := closedₛ squareorbitassertion_m (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ := ((((((((((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push A).push Y).push f).push m).push J₁).push J₂).push K).push flag₁).push flag₂).push sel
  have sat r : φ.denote ρ r ↔ SquareOrbitAssertion_d Z ω A Y f m J₁ J₂ K flag₁ flag₂ sel r := readₛ squareorbitassertion_sat_l Z Z.1 ..
  have tr := type_transfer Z stype hFo ((hF s).mpr hsA) ((hF t).mpr htA) φ ρ
    (Fin.cases hsel (Fin.cases hflag₂o (Fin.cases hflag₁o (Fin.cases hKo (Fin.cases hJ₂o (Fin.cases hJ₁o
      (Fin.cases hmo (Fin.cases hfo (Fin.cases hYo (Fin.cases hAo (fun _ => hωo)))))))))))
  have hassert : SquareOrbitAssertion_d Z ω A Y f m J₁ J₂ K flag₁ flag₂ sel s :=
    ⟨S₁,S₂,U₁,U₂,U,V,V₀,W,g,hJ₁S,hJ₂S,hflag₁,hflag₂,hcode,hU,hg,hmV,hcoord,hKW,hW⟩
  obtain ⟨S₁',S₂',U₁',U₂',U',V',V₀',W',g',hJ₁S',hJ₂S',hflag₁',hflag₂',hcode',hU',hg',hmV',hcoord',hKW',hW'⟩ :=
    (sat t).mp (tr.mp ((sat s).mpr hassert))
  have s₁Eq := mask_unique Z (mask_transport_invariant Z hs.1.1 ht he.1 align hJ₁ hJ₁S hS₁T inv₁) hJ₁S'
  have s₂Eq := mask_unique Z (mask_transport_invariant Z hs.1.1 ht he.1 align hJ₂ hJ₂S hS₂T inv₂) hJ₂S'
  subst S₁'; subst S₂'
  have u₁Eq := input_rep_unique Z hflag₁ hflag₁'
  have u₂Eq := input_rep_unique Z hflag₂ hflag₂'
  subst U₁'; subst U₂'
  have uEq := I.unique hcode hcode'
  subst U'
  have gEq := orbit_unique Z hw hf hg hg'
  subst g'
  have vEq := hg.1.1.2 m V V' hmV hmV'
  subst V'
  have v₀Eq := square_coordinate_unique Z hcoord hcoord'
  subst V₀'
  have hV₀ := square_coordinate_mem Z hY (hg.1.output_mem_of_pairMember hmV) hcoord
  have wEq := finitePart_unique Z hw ha ((hX V₀).mp hV₀) hW hW'
  subst W'
  exact mask_transport Z hs.1.1 ht he.1 align hK hKW hKW'

end HuMaoShen

#print axioms HuMaoShen.square_orbit_part_in_closure
#print axioms HuMaoShen.pe_preserves_square_part
