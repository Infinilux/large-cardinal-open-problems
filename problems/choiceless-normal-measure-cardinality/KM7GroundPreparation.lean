import KM7GroundTraceApproximation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateModel

/-! Actual measured Jensen inner model and the small-forcing case of
the approximation property. The canonical uniqueness and two-stage
closure point theorem are separate remaining obligations. -/

/-! The measured Jensen inner model construction. This is the existence
part of the usual L[U] preparation, not yet Kunen's uniqueness theorem. -/
set_option autoImplicit false
namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem measuredJensenGround {κ U : M.Domain} (ok : M.IsOrdinal κ) (nu : Nm_measure_d κ U) :
    ∃ (k : (ja_model_l Z U).Domain) (V : (ja_model_l Z U).Domain),
      k.val = κ ∧ (ja_model_l Z U).Models ZFC ∧ Nm_measure_d k V ∧
      ∀ x : (ja_model_l Z U).Domain, (ja_model_l Z U).mem x V ↔ M.mem x.val U := by
  let N := ja_model_l Z U
  have NC := ja_model_zfc_l Z U
  have NZ := ZFC.models_zf_l NC
  let k : N.Domain := ⟨κ,ja_member_ordinal_l Z U ok⟩
  obtain ⟨P,pow⟩ := ZF.exists_powerSet NZ k
  obtain ⟨a,X,oa,lev,px⟩ := P.property
  obtain ⟨T,tcut⟩ := ra_cut_exists_l (ZF.modelsKP Z) U P.val
  have jt : Ja_member_d U T := ⟨a,X,oa,lev,(ja_value_closed_l K oa lev).2 P.val px T tcut⟩
  let V : N.Domain := ⟨T,jt⟩
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := ja_full_l Z U
  have trace x : N.mem x V ↔ M.mem (e x) U := by
    change M.mem x.val T ↔ M.mem x.val U
    refine ((ra_cut_iff_l.mp tcut) x.val).trans ⟨And.right,fun h => ⟨(show N.mem x P from (pow x).mpr ?_),h⟩⟩
    intro y hy
    exact nu.ultra.1.1 x.val h y.val hy
  have nV := K7.normalTraceDownward Z NZ e ei full (k := k) (u := V) trace nu
  exact ⟨k,V,rfl,NC,nV,trace⟩

#print axioms measuredJensenGround
end KM7


/-! Countable small-forcing approximation, by collecting one ground
coordinate of opposite decisions for every pair of conditions. -/
set_option autoImplicit false
namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {P : K7.GenericPresentation M}
local_alias "Ex" => extension_l M Z P.B P.R P.z P.G
local_alias "EZ" => preserves_zf_l P.ord Z P.gen

private set_predicate SplitDecision_d / splitDecision_m (B R z b t p q x) in M using (Extensional M) :=
  ⟪∃ s, Check_d(b,x,s) ∧ Mem_force_d(B,R,z,p,s,t) ∧
    ∀ v, Below_d(B,R,z,v,q) → ¬ Mem_force_d(B,R,z,v,s,t)⟫

theorem smallDecisionWitnessSet {ω b D t : M.Domain}
    (hw : M.IsOmega ω) (small : M.CardinalLessOrEqual I P.B ω) :
    ∃ A, M.MemberSubset A D ∧ M.CardinalLessOrEqual I A ω ∧
      ∀ p q x, M.mem p P.B → M.mem q P.B → M.mem x D →
        SplitDecision_d (M := M) P.B P.R P.z b t p q x →
        ∃ y, M.mem y A ∧ SplitDecision_d (M := M) P.B P.R P.z b t p q y := by
  let Z := ZFC.models_zf_l ZC
  let B := P.B
  let R := P.R
  let z := P.z
  obtainₛ W,hW := ⟪B × B⟫ using I
  obtainₛ T,hT := ⟪w ∈ W | ∃ p q, KPair_d(w,p,q) ∧ ∃ x ∈ D, SplitDecision_d(B,R,z,b,t,p,q,x)⟫
  obtainₛ V,hV := ⟪T × D⟫ using I
  obtainₛ S,hS := ⟪v ∈ V | ∃ w x p q, KPair_d(v,w,x) ∧ KPair_d(w,p,q) ∧ SplitDecision_d(B,R,z,b,t,p,q,x)⟫
  have choiceRel w x : M.PairMember I w x S ↔ M.mem w T ∧ M.mem x D ∧
      ∃ p q, KPair_d M w p q ∧ SplitDecision_d (M := M) B R z b t p q x := by
    constructor
    · rintro ⟨v,vwx,vs⟩
      obtain ⟨vv,w',x',p,q,vwx',wpq,h⟩ := (hS v).mp vs
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M vwx vwx'
      obtain ⟨w',wt,x',xd,vwx'⟩ := (hV v).mp vv
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M vwx vwx'
      exact ⟨wt,xd,p,q,wpq,h⟩
    · rintro ⟨wt,xd,p,q,wpq,h⟩
      obtain ⟨v,vwx⟩ := I.total w x
      exact ⟨v,vwx,(hS v).mpr ⟨(hV v).mpr ⟨w,wt,x,xd,vwx⟩,w,x,p,q,vwx,wpq,h⟩⟩
  have total w (wt : M.mem w T) : ∃ x, M.mem x D ∧ M.PairMember I w x S := by
    obtain ⟨_,p,q,wpq,x,xd,h⟩ := (hT w).mp wt
    exact ⟨x,xd,(choiceRel w x).mpr ⟨wt,xd,p,q,wpq,h⟩⟩
  obtain ⟨f,ff,sel⟩ := ZFC.uniformize_l I ZC total
  obtainₛ A,hA := ⟪ranₛ(f)⟫ using I
  have Asub : M.MemberSubset A D := fun x hx => ((hA x).mp hx).elim fun _ hy => ff.output_mem_of_pairMember hy
  have fn : M.IsSetFunctionFromTo I f T A := ⟨ff.1,ff.2.1,fun w hw => (ff.2.2 w hw).imp fun x hx => ⟨(hA x).mpr ⟨w,hx.2⟩,hx.2⟩⟩
  have on : M.IsSetSurjectiveOnto I f T A := fun x hx => ((hA x).mp hx).imp fun w wx => ⟨ff.input_mem_of_pairMember wx,wx⟩
  have smW := ZF.countable_product_l I Z hw small small hW
  have smT := K7.Countable.smallSubset Z smW (fun x hx => ((hT x).mp hx).1)
  refine ⟨A,Asub,ZF.ordinal_image_bound_l I Z (hw.isOrdinal (ZF.modelsKP Z)) smT fn on,?_⟩
  intro p q x hp hq xd h
  obtain ⟨w,wpq⟩ := I.total p q
  have wt : M.mem w T := (hT w).mpr ⟨(hW w).mpr ⟨p,hp,q,hq,wpq⟩,p,q,wpq,x,xd,h⟩
  obtain ⟨y,ya,wy⟩ := fn.2.2 w wt
  obtain ⟨_,_,p',q',pq',dec⟩ := (choiceRel w y).mp (sel w y wy)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M wpq pq'
  exact ⟨y,ya,dec⟩

theorem smallForcingApproximation {ω b : M.Domain}
    (hw : M.IsOmega ω) (small : M.CardinalLessOrEqual I P.B ω)
    (hb : P.G b) (top : ∀ p, M.mem p P.B → Entry_d M p b P.R)
    (enumerate : Nat → M.Domain) (surj : Function.Surjective enumerate)
    (e : M.Domain → Ex.Domain)
    (ev : ∀ a t, Check_d M b a t → P.Value t (e a))
    (ei : Function.Injective e)
    (ef : ∀ a y, Ex.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) :
    SetApproximationAt Z e ω := by
  classical
  intro D T sub approx
  obtain ⟨t,nt,vt⟩ := value_name_l T
  obtain ⟨A,Asub,smA,witness⟩ := smallDecisionWitnessSet ZC (P := P) (b := b) (t := t) (D := D) hw small
  obtain ⟨C,hC⟩ := approx A Asub smA
  have hbB := (P.gen.proper b hb).1
  obtain ⟨a,ca,na,_⟩ := zf_check_l M Z hbB A
  obtain ⟨c,cc,nc,_⟩ := zf_check_l M Z hbB C
  let φ : Formula 1 3 := .forallMem (.bound 1) (.iff (.mem .newest (.bound 1)) (.mem .newest (.bound 3)))
  have closed : φ.FreeClosed := by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]
  let ρ : Env M 3 := ⟨fun i => [t,a,c].get i,fun _ => t⟩
  let η : Env Ex 3 := ⟨fun i => [T,e A,e C].get i,fun _ => T⟩
  have read {Y : Structure.{u}} (s x y : Y.Domain) :
      Formula.satisfies (⟨fun i => [s,x,y].get i,fun _ => s⟩ : Env Y 3) φ ↔
      ∀ z, Y.mem z x → (Y.mem z s ↔ Y.mem z y) := by
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff]
    rfl
  have val : Env_val_d (R := P.R) (z := P.z) (U := P.G) Z ρ η := by
    intro s
    cases s with
    | bound i => exact Fin.cases vt (fun j => Fin.cases (ev A a ca) (fun v => Fin.cases (ev C c cc) (fun f => f.elim0) v) j) i
    | free i => exact vt
  have em {x y : M.Domain} := KP.kp_mem_image_l e ei ef (x := x) (a := y)
  have truth : Formula.satisfies η φ := (read T (e A) (e C)).mpr (fun x hx => by
    obtain ⟨v,vA,rfl⟩ := (ef A x).mp hx
    exact (em.trans ((hC v).trans (and_iff_right vA))).symm)
  obtain ⟨r,gr,force⟩ := (forcing_truth_l P.ord Z P.gen φ closed ρ η val).mpr truth
  have rB := (P.gen.proper r gr).1
  have testGeneric p (pr : Below_d M P.B P.R P.z p r)
      (x : M.Domain) (xA : M.mem x A) {s : M.Domain} (cs : Check_d M b x s) :
      (Mem_force_d M P.B P.R P.z p s t → M.mem x C) ∧
      (Neg_d M P.B P.R P.z (fun v => Mem_force_d M P.B P.R P.z v s t) p → ¬ M.mem x C) := by
    obtain ⟨G,g,gp⟩ := P.asKY.through enumerate surj ⟨p,pr.1,pr.2.1⟩
    have gb := g.upward p b gp hbB (top p pr.1)
    have rg := g.upward p r gp rB pr.2.2
    let Y := extension_l M Z P.B P.R P.z G
    obtain ⟨j,jv,jf,ji⟩ := check_map_l P.ord Z g gb
    obtain ⟨s',sv⟩ := name_value_l (R := P.R) (z := P.z) (U := G) nt
    let η' : Env Y 3 := ⟨fun i => [s',j A,j C].get i,fun _ => s'⟩
    have val' : Env_val_d (R := P.R) (z := P.z) (U := G) Z ρ η' := by
      intro t
      cases t with
      | bound i => exact Fin.cases sv (fun j' => Fin.cases (jv A a ca) (fun v => Fin.cases (jv C c cc) (fun f => f.elim0) v) j') i
      | free i => exact sv
    have true' := (read s' (j A) (j C)).mp
      ((forcing_truth_l P.ord Z g φ closed ρ η' val').mp ⟨r,rg,force⟩)
      (j x) ((jf A (j x)).mpr ⟨x,xA,rfl⟩)
    have mx : Y.mem (j x) (j C) ↔ M.mem x C := KP.kp_mem_image_l j ji jf
    constructor
    · intro h
      exact mx.mp (true'.mp ((qval_mem_forcing_l P.ord Z g (jv x s cs) sv).mp ⟨p,gp,h⟩))
    · intro h cx
      have ms := true'.mpr (mx.mpr cx)
      obtain ⟨q,gq,qp⟩ := (qval_mem_forcing_l P.ord Z g (jv x s cs) sv).mpr ms
      obtain ⟨v,gv,vp,vq⟩ := g.directed p q gp gq
      have hv := g.proper v gv
      have vv : Mem_force_d M P.B P.R P.z v s t :=
        ⟨hv.1,fun w hw => qp.2 w (below_trans_l P.ord qp.1 hw ⟨hv.1,hv.2,vq⟩)⟩
      exact h v ⟨hv.1,hv.2,vp⟩ vv
  have noOpposite p q (pr : Below_d M P.B P.R P.z p r) (qr : Below_d M P.B P.R P.z q r)
      x (xd : M.mem x D) (h : SplitDecision_d (M := M) P.B P.R P.z b t p q x) : False := by
    obtain ⟨y,ya,s,sy,good,bad⟩ := witness p q x pr.1 qr.1 xd h
    exact (testGeneric q qr y ya sy).2 bad ((testGeneric p pr y ya sy).1 good)
  let B := P.B
  let R := P.R
  let z := P.z
  obtainₛ U,hU := ⟪x ∈ D | ∃ p s, Below_d(B,R,z,p,r) ∧ Check_d(b,x,s) ∧ Mem_force_d(B,R,z,p,s,t)⟫
  refine ⟨U,EZ.1.eq_of_same_members (e U) T ?_⟩
  intro y
  constructor
  · intro h
    obtain ⟨x,xU,rfl⟩ := (ef U y).mp h
    obtain ⟨xD,p,s,pr,cs,good⟩ := (hU x).mp xU
    apply Classical.byContradiction
    intro no
    have lower : Lower_d M B R z (fun q => Mem_force_d M B R z q s t) := by
      intro p q hp qp h
      exact ⟨qp.1,fun w wq => h.2 w (below_trans_l P.ord hp wq qp)⟩
    obtain ⟨q,gq,bad⟩ := (generic_neg_l P.ord Z P.gen
      (mem_force_defined_l M Z.1 B R z s t) lower).mpr
      (fun h => no ((qval_mem_forcing_l P.ord Z P.gen (ev x s cs) vt).mp h))
    obtain ⟨v,gv,vr,vq⟩ := P.gen.directed r q gr gq
    have hv := P.gen.proper v gv
    have bad' : Neg_d M B R z (fun w => Mem_force_d M B R z w s t) v :=
      fun w wv => bad w (below_trans_l P.ord (P.gen.proper q gq).1 wv ⟨hv.1,hv.2,vq⟩)
    exact noOpposite p v pr ⟨hv.1,hv.2,vr⟩ x xD ⟨s,cs,good,bad'⟩
  · intro h
    obtain ⟨x,xd,rfl⟩ := (ef D y).mp (sub y h)
    obtain ⟨s,cs,_,_⟩ := zf_check_l M Z hbB x
    obtain ⟨p,gp,good⟩ := (qval_mem_forcing_l P.ord Z P.gen (ev x s cs) vt).mpr h
    obtain ⟨q,gq,qr,qp⟩ := P.gen.directed r p gr gp
    have hq := P.gen.proper q gq
    have good' : Mem_force_d M B R z q s t :=
      ⟨hq.1,fun w wq => good.2 w (below_trans_l P.ord good.1 wq ⟨hq.1,hq.2,qp⟩)⟩
    exact (ef U (e x)).mpr ⟨x,(hU x).mpr ⟨xd,q,s,⟨hq.1,hq.2,qr⟩,cs,good'⟩,rfl⟩

#print axioms smallDecisionWitnessSet
#print axioms smallForcingApproximation
end KM7
