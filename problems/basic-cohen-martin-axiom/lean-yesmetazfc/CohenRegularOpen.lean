import CohenFailure

/-! Native regular-open completion of a separative poset, using downward
closed subsets. Every power set and arbitrary join is model-internal. -/
namespace BasicCohenNative
open YesMetaZFC.SetTheory InnerModel Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate Down_d / down_m (P R U) in M using I :=
  ⟪U⊆P ∧ ∀ p∈U, ∀ q∈P, Formula.satisfies_orderedPairMem_iff(q,p,R) → q∈U⟫
set_predicate BelowDense_d / belowdense_m (P R U p) in M using I :=
  ⟪∀ q∈P, Formula.satisfies_orderedPairMem_iff(q,p,R) →
    ∃ r∈U, Formula.satisfies_orderedPairMem_iff(r,q,R)⟫
set_predicate RO_d / ro_m (P R U) in M using Z,I :=
  ⟪U⊆P ∧ ∀ p∈P, p∈U ↔ BelowDense_d(P,R,U,p)⟫
set_predicate Reg_d / reg_m (P R U V) in M using Z,I :=
  ⟪∀ p, p∈V ↔ p∈P ∧ BelowDense_d(P,R,U,p)⟫
set_predicate Neg_d / neg_m (P R U V) in M using I :=
  ⟪∀ p, p∈V ↔ p∈P ∧ ∀ q∈U, ¬ Formula.satisfies_orderedPairMem_iff(q,p,R)⟫

theorem ro_down {P R U : M.Domain} (hR : PartialOrder_d Z P R) (hu : RO_d Z P R U) :
    Down_d Z P R U := by
  exact ⟨hu.1,fun p hp q hq hqp => (hu.2 q hq).mpr
    (fun t ht htq => (hu.2 p (hu.1 p hp)).mp hp t ht (hR.2.2.1 t q p htq hqp))⟩

theorem reg_exists (P R U : M.Domain) (hR : PartialOrder_d Z P R) (_hsub : M.MemberSubset U P) :
    ∃ V, Reg_d Z P R U V ∧ RO_d Z P R V := by
  obtainₛ V,hV := ⟪p∈P | BelowDense_d(P,R,U,p)⟫ using I
  refine ⟨V,hV,fun p hp => ((hV p).mp hp).1,fun p hp => ?_⟩
  constructor
  · intro hv q hq hqp
    exact ⟨q,(hV q).mpr ⟨hq,fun s hs hsq => ((hV p).mp hv).2 s hs (hR.2.2.1 s q p hsq hqp)⟩,hR.1 q hq⟩
  · intro h
    refine (hV p).mpr ⟨hp,fun q hq hqp => ?_⟩
    obtain ⟨r,hr,hrq⟩ := h q hq hqp
    have hrP := ((hV r).mp hr).1
    obtain ⟨s,hs,hsr⟩ := ((hV r).mp hr).2 r hrP (hR.1 r hrP)
    exact ⟨s,hs,hR.2.2.1 s r q hsr hrq⟩

theorem dense_closure_mono {P R U V W : M.Domain} (hV : Reg_d Z P R U V)
    (hW : RO_d Z P R W) (hUW : M.MemberSubset U W) : M.MemberSubset V W := by
  intro p hp
  obtain ⟨hpP,hd⟩ := (hV p).mp hp
  exact (hW.2 p hpP).mpr (fun q hq hqp => by
    obtain ⟨r,hr,hrq⟩ := hd q hq hqp
    exact ⟨r,hUW r hr,hrq⟩)

theorem down_in_reg {P R U V : M.Domain} (hR : PartialOrder_d Z P R) (hu : Down_d Z P R U)
    (hV : Reg_d Z P R U V) : M.MemberSubset U V := by
  intro p hp
  exact (hV p).mpr ⟨hu.1 p hp,fun q hq hqp => ⟨q,hu.2 p hp q hq hqp,hR.1 q hq⟩⟩

theorem ro_meet {P R U V W : M.Domain} (hR : PartialOrder_d Z P R) (hU : RO_d Z P R U) (hV : RO_d Z P R V)
    (hW : ∀ p, M.mem p W ↔ M.mem p U ∧ M.mem p V) :
    RO_d Z P R W := by
  refine ⟨fun p hp => hU.1 p ((hW p).mp hp).1,fun p hp => ?_⟩
  constructor
  · intro hw q hq hqp
    exact ⟨q,(hW q).mpr ⟨(ro_down Z hR hU).2 p ((hW p).mp hw).1 q hq hqp,
      (ro_down Z hR hV).2 p ((hW p).mp hw).2 q hq hqp⟩,hR.1 q hq⟩
  · intro hd
    refine (hW p).mpr ⟨(hU.2 p hp).mpr ?_,(hV.2 p hp).mpr ?_⟩
    · intro q hq hqp
      obtain ⟨r,hr,hrq⟩ := hd q hq hqp
      exact ⟨r,((hW r).mp hr).1,hrq⟩
    · intro q hq hqp
      obtain ⟨r,hr,hrq⟩ := hd q hq hqp
      exact ⟨r,((hW r).mp hr).2,hrq⟩

theorem ro_neg_exists {P R U : M.Domain} (hR : PartialOrder_d Z P R)
    (hU : RO_d Z P R U) : ∃ V, Neg_d Z P R U V ∧ RO_d Z P R V := by
  obtainₛ V,hV := ⟪p∈P | ∀ q∈U, ¬ Formula.satisfies_orderedPairMem_iff(q,p,R)⟫ using I
  refine ⟨V,hV,fun p hp => ((hV p).mp hp).1,fun p hp => ?_⟩
  constructor
  · intro hv q hq hqp
    exact ⟨q,(hV q).mpr ⟨hq,fun r hr hrq => ((hV p).mp hv).2 r hr (hR.2.2.1 r q p hrq hqp)⟩,hR.1 q hq⟩
  · intro hd
    refine (hV p).mpr ⟨hp,fun q hq hqp => ?_⟩
    obtain ⟨r,hr,hrq⟩ := hd q (hU.1 q hq) hqp
    have hrP := ((hV r).mp hr).1
    have hrU := (ro_down Z hR hU).2 q hq r hrP hrq
    exact ((hV r).mp hr).2 r hrU (hR.1 r hrP)

theorem ro_space (P R : M.Domain) : ∃ L, ∀ U, M.mem U L ↔ RO_d Z P R U := by
  obtainₛ L,hL := ⟪U∈𝒫(P) | RO_d(P,R,U)⟫ using I
  exact ⟨L,fun U => (hL U).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩⟩

theorem ro_bottom {P R e : M.Domain} (hR : PartialOrder_d Z P R) (he : ∀ x, ¬ M.mem x e) :
    RO_d Z P R e := by
  refine ⟨fun x hx => (he x hx).elim,fun p hp => ⟨fun hp' => (he p hp').elim,fun hd => ?_⟩⟩
  obtain ⟨r,hr,_⟩ := hd p hp (hR.1 p hp)
  exact (he r hr).elim

theorem ro_top {P R : M.Domain} (hR : PartialOrder_d Z P R) : RO_d Z P R P :=
  ⟨fun _ h => h,fun _p hp => ⟨fun _ q hq _ => ⟨q,hq,hR.1 q hq⟩,fun _ => hp⟩⟩

/-- A concrete characterization of a complete Boolean algebra by the
subset order: arbitrary least upper bounds and greatest lower bounds,
binary distributivity, and complements. -/
set_predicate Meet_d / meet_m (L U V W) in M :=
  ⟪W∈L ∧ W⊆U ∧ W⊆V ∧ ∀ T∈L, T⊆U → T⊆V → T⊆W⟫
set_predicate Join_d / join_m (L U V W) in M :=
  ⟪W∈L ∧ U⊆W ∧ V⊆W ∧ ∀ T∈L, U⊆T → V⊆T → W⊆T⟫
set_predicate CompleteBoolean_d / completebool_m (L e top) in M using Z :=
  ⟪e∈L ∧ top∈L ∧ (∀ U∈L,e⊆U ∧ U⊆top) ∧
    (∀ F, F⊆L → ∃ W∈L, (∀ U∈F,U⊆W) ∧ ∀ T∈L, (∀ U∈F,U⊆T) → W⊆T) ∧
    (∀ F, F⊆L → ∃ W∈L, (∀ U∈F,W⊆U) ∧ ∀ T∈L, (∀ U∈F,T⊆U) → T⊆W) ∧
    (∀ U∈L, ∃ V∈L, Meet_d(L,U,V,e) ∧ Join_d(L,U,V,top)) ∧
    (∀ U∈L, ∀ V∈L, ∀ W∈L, ∀ J A B C D,
      Join_d(L,V,W,J) → Meet_d(L,U,J,A) → Meet_d(L,U,V,B) → Meet_d(L,U,W,C) →
        Join_d(L,B,C,D) → Formula.satisfies_extensionalEq_iff_eq(A,D))⟫

theorem ro_complete_boolean {P R L e : M.Domain} (hR : PartialOrder_d Z P R)
    (hL : ∀ U, M.mem U L ↔ RO_d Z P R U) (he : ∀ x, ¬ M.mem x e) :
    CompleteBoolean_d L e P := by
  have eL := (hL e).mpr (ro_bottom Z hR he)
  have PL := (hL P).mpr (ro_top Z hR)
  have meet_exists U V (hu : M.mem U L) (hv : M.mem V L) :
      ∃ W, Meet_d L U V W ∧ ∀ p, M.mem p W ↔ M.mem p U ∧ M.mem p V := by
    obtainₛ W,hW := ⟪p∈U | p∈V⟫
    exact ⟨W,⟨(hL W).mpr (ro_meet Z hR ((hL U).mp hu) ((hL V).mp hv) hW),
       fun p hp => ((hW p).mp hp).1,fun p hp => ((hW p).mp hp).2,
       fun T hT hTU hTV p hp => (hW p).mpr ⟨hTU p hp,hTV p hp⟩⟩,hW⟩
  have join_exists U V (hu : M.mem U L) (hv : M.mem V L) :
      ∃ W, Join_d L U V W ∧ ∃ Q, M.IsUnionOfTwo Q U V ∧ Reg_d Z P R Q W := by
    obtainₛ Q,hQ := ⟪U ∪ V⟫
    have sub : M.MemberSubset Q P := fun p hp => ((hQ p).mp hp).elim
      (((hL U).mp hu).1 p) (((hL V).mp hv).1 p)
    obtain ⟨W,hW,hro⟩ := reg_exists Z P R Q hR sub
    have down : Down_d Z P R Q := ⟨sub,fun p hp q hq hqp =>
      (hQ q).mpr (((hQ p).mp hp).elim
        (fun h => Or.inl ((ro_down Z hR ((hL U).mp hu)).2 p h q hq hqp))
        (fun h => Or.inr ((ro_down Z hR ((hL V).mp hv)).2 p h q hq hqp)))⟩
    have into := down_in_reg Z hR down hW
    exact ⟨W,⟨(hL W).mpr hro,fun p hp => into p ((hQ p).mpr (Or.inl hp)),
      fun p hp => into p ((hQ p).mpr (Or.inr hp)),
      fun T ht hut hvt => dense_closure_mono Z hW ((hL T).mp ht)
        (fun p hp => ((hQ p).mp hp).elim (hut p) (hvt p))⟩,Q,hQ,hW⟩
  refine ⟨eL,PL,fun U hu => ⟨fun p hp => (he p hp).elim,((hL U).mp hu).1⟩,?_,?_,?_,?_⟩
  · intro F hF
    obtainₛ Q,hQ := ⟪⋃F⟫
    have sub : M.MemberSubset Q P := fun p hp => by
      obtain ⟨U,hu,hp⟩ := (hQ p).mp hp
      exact ((hL U).mp (hF U hu)).1 p hp
    have down : Down_d Z P R Q := ⟨sub,fun p hp q hq hqp => by
      obtain ⟨U,hu,hp⟩ := (hQ p).mp hp
      exact (hQ q).mpr ⟨U,hu,(ro_down Z hR ((hL U).mp (hF U hu))).2 p hp q hq hqp⟩⟩
    obtain ⟨W,hW,hro⟩ := reg_exists Z P R Q hR sub
    have into := down_in_reg Z hR down hW
    exact ⟨W,(hL W).mpr hro,fun U hu p hp => into p ((hQ p).mpr ⟨U,hu,hp⟩),
      fun T ht hT => dense_closure_mono Z hW ((hL T).mp ht) (fun p hp => by
        obtain ⟨U,hu,hp⟩ := (hQ p).mp hp; exact hT U hu p hp)⟩
  · intro F hF
    obtainₛ W,hW := ⟪p∈P | ∀ U∈F,p∈U⟫
    have hro : RO_d Z P R W := by
      refine ⟨fun p hp => ((hW p).mp hp).1,fun p hp => ?_⟩
      constructor
      · intro hw q hq hqp
        exact ⟨q,(hW q).mpr ⟨hq,fun U hu => (ro_down Z hR ((hL U).mp (hF U hu))).2 p
          (((hW p).mp hw).2 U hu) q hq hqp⟩,hR.1 q hq⟩
      · intro hd
        exact (hW p).mpr ⟨hp,fun U hu => (((hL U).mp (hF U hu)).2 p hp).mpr (fun q hq hqp => by
          obtain ⟨r,hr,hrq⟩ := hd q hq hqp
          exact ⟨r,((hW r).mp hr).2 U hu,hrq⟩)⟩
    exact ⟨W,(hL W).mpr hro,fun U hu p hp => ((hW p).mp hp).2 U hu,fun T ht hs p hp =>
      (hW p).mpr ⟨((hL T).mp ht).1 p hp,fun U hu => hs U hu p hp⟩⟩
  · intro U hu
    obtain ⟨V,hV,hroV⟩ := ro_neg_exists Z hR ((hL U).mp hu)
    have hv := (hL V).mpr hroV
    refine ⟨V,hv,⟨eL,fun p hp => (he p hp).elim,fun p hp => (he p hp).elim,?_⟩,
      ⟨PL,((hL U).mp hu).1,hroV.1,?_⟩⟩
    · intro T ht hTU hTV p hp
      exact (((hV p).mp (hTV p hp)).2 p (hTU p hp) (hR.1 p (((hL T).mp ht).1 p hp))).elim
    · intro T ht hTU hTV p hp
      refine (((hL T).mp ht).2 p hp).mpr (fun q hq hqp => ?_)
      classical
      by_cases ex : ∃ r, M.mem r U ∧ M.PairMember I r q R
      · obtain ⟨r,hr,hrq⟩ := ex
        exact ⟨r,hTU r hr,hrq⟩
      · exact ⟨q,hTV q ((hV q).mpr ⟨hq,fun r hr hrq => ex ⟨r,hr,hrq⟩⟩),hR.1 q hq⟩
  · intro U hu V hv W hw J A B C D hJ hA hB hC hD
    obtain ⟨J',hJ',Q,hQ,hreg⟩ := join_exists V W hv hw
    obtain ⟨A',hA',ha'⟩ := meet_exists U J hu hJ.1
    obtain ⟨B',hB',hb'⟩ := meet_exists U V hu hv
    obtain ⟨C',hC',hc'⟩ := meet_exists U W hu hw
    obtain ⟨D',hD',Q',hQ',hreg'⟩ := join_exists B C hB.1 hC.1
    have eqMeet X Y W W' (hW : Meet_d L X Y W) (hW' : Meet_d L X Y W') : W=W' :=
      Z.1.eq_of_same_members W W' (fun p => ⟨hW'.2.2.2 W hW.1 hW.2.1 hW.2.2.1 p,
        hW.2.2.2 W' hW'.1 hW'.2.1 hW'.2.2.1 p⟩)
    have eqJoin X Y W W' (hW : Join_d L X Y W) (hW' : Join_d L X Y W') : W=W' :=
      Z.1.eq_of_same_members W W' (fun p => ⟨hW.2.2.2 W' hW'.1 hW'.2.1 hW'.2.2.1 p,
        hW'.2.2.2 W hW.1 hW.2.1 hW.2.2.1 p⟩)
    have ej := eqJoin V W J J' hJ hJ'
    have ea := eqMeet U J A A' hA hA'
    have eb := eqMeet U V B B' hB hB'
    have ec := eqMeet U W C C' hC hC'
    have ed := eqJoin B C D D' hD hD'
    have ja p : M.mem p J ↔ M.mem p P ∧ BelowDense_d Z P R Q p := ej ▸ hreg p
    have ba p : M.mem p B ↔ M.mem p U ∧ M.mem p V := eb ▸ hb' p
    have ca p : M.mem p C ↔ M.mem p U ∧ M.mem p W := ec ▸ hc' p
    have aa p : M.mem p A ↔ M.mem p U ∧ M.mem p J := ea ▸ ha' p
    have da p : M.mem p D ↔ M.mem p P ∧ BelowDense_d Z P R Q' p := ed ▸ hreg' p
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro hp
      obtain ⟨hpU,hpJ⟩ := (aa p).mp hp
      obtain ⟨hpP,hd⟩ := (ja p).mp hpJ
      refine (da p).mpr ⟨hpP,fun q hq hqp => ?_⟩
      obtain ⟨r,hr,hrq⟩ := hd q hq hqp
      have hrP := (hR.2.1 r q hrq).1
      have hrU := (ro_down Z hR ((hL U).mp hu)).2 p hpU r hrP (hR.2.2.1 r q p hrq hqp)
      exact ⟨r,(hQ' r).mpr (((hQ r).mp hr).elim
        (fun hrV => Or.inl ((ba r).mpr ⟨hrU,hrV⟩)) (fun hrW => Or.inr ((ca r).mpr ⟨hrU,hrW⟩))),hrq⟩
    · intro hp
      obtain ⟨hpP,hd⟩ := (da p).mp hp
      refine (aa p).mpr ⟨(((hL U).mp hu).2 p hpP).mpr ?_,(ja p).mpr ⟨hpP,?_⟩⟩
      · intro q hq hqp
        obtain ⟨r,hr,hrq⟩ := hd q hq hqp
        exact ⟨r,((hQ' r).mp hr).elim (fun hrB => ((ba r).mp hrB).1) (fun hrC => ((ca r).mp hrC).1),hrq⟩
      · intro q hq hqp
        obtain ⟨r,hr,hrq⟩ := hd q hq hqp
        exact ⟨r,(hQ r).mpr (((hQ' r).mp hr).elim
          (fun hrB => Or.inl ((ba r).mp hrB).2) (fun hrC => Or.inr ((ca r).mp hrC).2)),hrq⟩

end BasicCohenNative
