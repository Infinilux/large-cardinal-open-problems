import KM7CountableFloor
import Karagila7Kaplan.FusionHeadDensify

/-! Actual upper classification of every projected normal measure reduced
to inclusion of the designated ground measure. Bounded-alphabet fusion
and the selection of a literal cell are proved, not assumed. -/

/-! The upper classification is reduced to the ground-measure restriction.
In an actual projected generic the cell selector is an internal function,
and normality selects a literal cell. -/
set_option autoImplicit false
namespace K7.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Model.Forcing.Internal
open LargeCardinal Ideal Karagila7.Native
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) {P : GenericPresentation M}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "Ex" => extension_l M Z P.B P.R P.z P.G
local_alias "EZ" => preserves_zf_l P.ord Z P.gen
local_alias "IE" => kp_pair_l (ZF.modelsKP EZ)

theorem genericTotal {X L J r : M.Domain}
    (src : Source Z P X L J) (hr : M.mem r L)
    (single : Id_nonprincipal_d X J)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    {x : M.Domain} (hx : M.mem x X) :
    ∃ y p, P.G p ∧ Entry_d M x y p := by
  obtain ⟨D,hD,rd⟩ := single x hx
  have dx : M.MemberSubset D X := fun a ha => ((rd a).mp ha).symm ▸ hx
  let B := P.B
  obtainₛ T,hT := ⟪p ∈ B | ∃ a, Entry_d(x,a,p)⟫
  obtain ⟨p,gp⟩ := P.gen.inhabited
  have dense : Dense_d M P.B P.R P.z (fun q => M.mem q T) p := by
    intro q bq
    obtain ⟨v,hv,qv,assign⟩ := extendDomain Z ((src.pool q).mp bq.1) hr hD dx unionSmall
    have vb := (src.pool v).mpr hv
    exact ⟨v,⟨vb,src.ne Z vb,(src.rel v q).mpr ⟨vb,bq.1,qv⟩⟩,
      (hT v).mpr ⟨vb,assign x ((rd x).mpr rfl)⟩⟩
  obtain ⟨seed,g,hs⟩ := P.gen.meets p gp T dense
  obtain ⟨y,xy⟩ := ((hT seed).mp hs).2
  exact ⟨y,seed,g,xy⟩

theorem actualGenericGraph {X L J r b : M.Domain}
    (src : Source Z P X L J) (hr : M.mem r L)
    (single : Id_nonprincipal_d X J)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (hb : P.G b)
    (e : M.Domain → Ex.Domain)
    (ev : ∀ a t, Check_d M b a t → P.Value t (e a))
    (ei : Function.Injective e)
    (ef : ∀ a y, Ex.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) :
    ∃ F : Ex.Domain, Ex.IsSetFunctionFromTo IE F (e X) (e L) ∧
      ∀ x y, Entry_d Ex x y F ↔ ∃ a c p, M.mem a X ∧ M.mem c L ∧
        e a = x ∧ e c = y ∧ P.G p ∧ Entry_d M a c p := by
  let B := P.B
  obtainₛ D,hD := ⟪X × L⟫ using I
  obtainₛ T,hT := ⟪D × B⟫ using I
  obtainₛ C,hC := ⟪v ∈ T | ∃ d p, KPair_d(v,d,p) ∧ d ∈ p⟫
  have coeff d p : Entry_d M d p C ↔ M.mem d D ∧ M.mem p B ∧ M.mem d p := by
    constructor
    · rintro ⟨v,vdp,vc⟩
      obtain ⟨vt,d',p',vc',dp⟩ := (hC v).mp vc
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M vdp vc'
      obtain ⟨d',dd,p',pb,tag⟩ := (hT v).mp vt
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M vdp tag
      exact ⟨dd,pb,dp⟩
    · rintro ⟨dd,pb,dp⟩
      obtain ⟨v,tag⟩ := I.total d p
      exact ⟨v,tag,(hC v).mpr ⟨(hT v).mpr ⟨d,dd,p,pb,tag⟩,d,p,tag,dp⟩⟩
  obtain ⟨t,nt⟩ := checkedConditionName_exists Z (P.gen.proper b hb).1 D C
  obtain ⟨F,vF⟩ := name_value_l (R := P.R) (z := P.z) (U := P.G) nt.name
  have read := checkedConditionName_value Z P.ord P.gen (P.gen.proper b hb).1 nt e ev vF
  have code {d a c : M.Domain} : KPair_d Ex (e d) (e a) (e c) ↔ KPair_d M d a c :=
    KP.kp_code_image_l (ZF.modelsKP Z) (ZF.modelsKP EZ) e ei ef
  have graph v (hv : Ex.mem v F) : ∃ x y, KPair_d Ex v x y := by
    obtain ⟨d,dd,rfl,_,_,_⟩ := (read v).mp hv
    obtain ⟨a,_,c,_,tag⟩ := (hD d).mp dd
    exact ⟨e a,e c,code.mpr tag⟩
  have row x y : Entry_d Ex x y F ↔ ∃ a c p, M.mem a X ∧ M.mem c L ∧ e a = x ∧ e c = y ∧ P.G p ∧ Entry_d M a c p := by
    constructor
    · rintro ⟨v,tag,hv⟩
      obtain ⟨d,dd,rfl,p,gp,dc⟩ := (read v).mp hv
      obtain ⟨a,ha,c,hc,ac⟩ := (hD d).mp dd
      obtain ⟨ex,ey⟩ := kpair_injective_l Ex (code.mpr ac) tag
      exact ⟨a,c,p,ha,hc,ex,ey,gp,d,ac,((coeff d p).mp dc).2.2⟩
    · rintro ⟨a,c,p,ha,hc,rfl,rfl,gp,d,ac,dp⟩
      have dd := (hD d).mpr ⟨a,ha,c,hc,ac⟩
      exact ⟨e d,code.mpr ac,(read (e d)).mpr ⟨d,dd,rfl,p,gp,(coeff d p).mpr ⟨dd,(P.gen.proper p gp).1,dp⟩⟩⟩
  have total x (hx : Ex.mem x (e X)) : ∃ y, Ex.mem y (e L) ∧ Entry_d Ex x y F := by
    obtain ⟨a,ha,rfl⟩ := (ef X x).mp hx
    obtain ⟨c,p,gp,ac⟩ := genericTotal Z src hr single unionSmall ha
    have hc := ((src.pool p).mp (P.gen.proper p gp).1).1.2 a c ac |>.2
    exact ⟨e c,(ef L (e c)).mpr ⟨c,hc,rfl⟩,(row _ _).mpr ⟨a,c,p,ha,hc,rfl,rfl,gp,ac⟩⟩
  refine ⟨F,⟨⟨graph,?_⟩,fun x => ⟨fun hx => (total x hx).elim fun y h => ⟨y,h.2⟩,?_⟩,total⟩,row⟩
  · intro x y v xy xv
    obtain ⟨a,c,p,_,_,ax,cy,gp,ac⟩ := (row x y).mp xy
    obtain ⟨a',c',q,_,_,ax',cv,gq,ac'⟩ := (row x v).mp xv
    have aa := ei (ax.trans ax'.symm)
    subst a'
    obtain ⟨t,gt,tp,tq⟩ := P.gen.directed p q gp gq
    have cc := ((src.pool t).mp (P.gen.proper t gt).1).1.1.2 a c c'
      (entryOfSub ((src.rel t p).mp tp).2.2 ac) (entryOfSub ((src.rel t q).mp tq).2.2 ac')
    exact cy.symm.trans ((congrArg e cc).trans cv)
  · rintro ⟨y,xy⟩
    obtain ⟨a,_,_,ha,_,ax,_,_,_⟩ := (row x y).mp xy
    exact (ef X x).mpr ⟨a,ha,ax⟩

theorem normalSelectsCell {X L J r b κ U : M.Domain}
    (src : Source Z P X L J) (hr : M.mem r L)
    (single : Id_nonprincipal_d X J)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (hb : P.G b)
    (e : M.Domain → Ex.Domain)
    (ev : ∀ a t, Check_d M b a t → P.Value t (e a))
    (ei : Function.Injective e)
    (ef : ∀ a y, Ex.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (coordinates : M.MemberSubset X κ)
    (labels : M.MemberSubset L κ)
    (regressive : ∀ a, M.mem a X → ∀ c, M.mem c L → M.mem c a)
    {ν : Ex.Domain} (normal : Nm_measure_d (M := Ex) (e κ) ν)
    (large : M.mem X U) (extensionLaw : ∀ x, Ex.mem x (e U) → Ex.mem x ν) :
    ∃ (i C t : M.Domain) (S : Ex.Domain), M.mem i L ∧
      CheckedConditionName (M := M) P.B b X C t ∧
      (∀ x p, Entry_d M x p C ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i p) ∧
      P.Value t S ∧ Ex.mem S ν := by
  have EZ := preserves_zf_l P.ord Z P.gen
  obtain ⟨F,FF,read⟩ := actualGenericGraph Z src hr single unionSmall hb e ev ei ef
  have Xsub : Ex.MemberSubset (e X) (e κ) := KP.kp_sub_image_l e ef coordinates
  have Lsub : Ex.MemberSubset (e L) (e κ) := KP.kp_sub_image_l e ef labels
  let k := e κ
  let X' := e X
  obtainₛ (point) g,gf,gr := ⟪x ∈ k ↦ y ∈ k |
      (x ∈ X' ∧ Entry_d(x,y,F)) ∨ (x ∉ X' ∧ x = y)⟫ using IE
  case value =>
    intro x hx
    by_cases xx : Ex.mem x X'
    · obtain ⟨y,hy,xy⟩ := FF.2.2 x xx
      refine ⟨y,Lsub y hy,.inl ⟨xx,xy⟩,?_⟩
      intro z hz
      rcases hz with ⟨_,xz⟩|⟨no,_⟩
      · exact FF.1.2 x y z xy xz
      · exact (no xx).elim
    · refine ⟨x,hx,.inr ⟨xx,rfl⟩,?_⟩
      intro z hz
      rcases hz with ⟨yes,_⟩|⟨_,eq⟩
      · exact (xx yes).elim
      · exact eq
  have Xlarge : Ex.mem X' ν := extensionLaw _ ((ef U (e X)).mpr ⟨X,large,rfl⟩)
  have regress x y (hx : Ex.mem x X') (xy : Rd_entry_d x y g) : Ex.mem y x := by
    obtain ⟨_,⟨_,xf⟩|⟨no,_⟩⟩ := (gr x y).mp xy
    · obtain ⟨a,c,_,ha,hc,rfl,rfl,_,_⟩ := (read x y).mp xf
      exact (ef a (e c)).mpr ⟨c,regressive a ha c hc,rfl⟩
    · exact (no hx).elim
  obtain ⟨β,T,βk,Tlarge,tr⟩ := normal.normal X' g Xlarge (fn0_of_function_l (ZF.modelsKP EZ) gf) regress
  obtain ⟨x,xT⟩ := normal.ultra.2.1 T Tlarge
  obtain ⟨xx,xβ⟩ := (tr x).mp xT
  obtain ⟨_,⟨_,xf⟩|⟨no,_⟩⟩ := (gr x β).mp xβ
  · obtain ⟨_,i,_,_,hi,_,ib,_,_⟩ := (read x β).mp xf
    obtain ⟨C,t,ct,cr⟩ := nativeCell_exists Z X P.B i (P.gen.proper b hb).1
    obtain ⟨S,vS⟩ := name_value_l (R := P.R) (z := P.z) (U := P.G) ct.name
    have cRead := checkedConditionName_value Z P.ord P.gen (P.gen.proper b hb).1 ct e ev vS
    have sub : Ex.MemberSubset T S := by
      intro x' hx'
      obtain ⟨xx',xβ'⟩ := (tr x').mp hx'
      obtain ⟨_,⟨_,xf'⟩|⟨no',_⟩⟩ := (gr x' β).mp xβ'
      · obtain ⟨a,c,p,ha,_,ae,ce,gp,ac⟩ := (read x' β).mp xf'
        have ic := ei (ce.trans ib.symm)
        subst c
        exact (cRead x').mpr ⟨a,ha,ae,p,gp,(cr a p).mpr ⟨ha,(P.gen.proper p gp).1,ac⟩⟩
      · exact (no' xx').elim
    have bound : Ex.MemberSubset S k := by
      intro y hy
      obtain ⟨a,ha,rfl,_,_,_⟩ := (cRead y).mp hy
      exact (ef κ (e a)).mpr ⟨a,coordinates a ha,rfl⟩
    exact ⟨i,C,t,S,hi,ct,cr,vS,normal.ultra.1.2.2.1 T S Tlarge sub bound⟩
  · exact (no xx).elim

#print axioms genericTotal
#print axioms actualGenericGraph
#print axioms normalSelectsCell
end K7.Native


/-! Per-letter fusion for arbitrary nonempty label sets contained in one
small ordinal, including the projected countable alphabet. -/
set_option autoImplicit false
namespace K7.Seed
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel LargeCardinal Ideal Model.Forcing.Internal Karagila7.Native
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
    (Z : M.Models ZF) (W : N.Models ZF)
    {j : M.Domain → N.Domain} (el : Pe_d j)
set_option maxHeartbeats 2200000

set_predicate BoundedGroundOrder / BoundedGroundOrderCode (B R X κ) in M using (Extensional M) :=
  ⟪(∀ x ∈ X, x ∈ κ) ∧
    (∀ x ∈ κ, ∀ a ∈ κ, Formula.satisfies_extensionalEq_iff_eq(x,a) ∨ x ∈ a ∨ a ∈ x) ∧
    (∀ r ∈ B, ∀ q ∈ B, Entry_d(r,q,R) → ∀ w ∈ q, w ∈ r)⟫

include el Z W in
private theorem BoundedGroundOrderTr {B R X κ : M.Domain} : BoundedGroundOrder (M := M) B R X κ ↔
    BoundedGroundOrder (M := N) (j B) (j R) (j X) (j κ) := by
  let φ : Formula 1 4 := BoundedGroundOrderCode (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have tr := el φ (by simp -implicitDefEqProofs [φ]) ⟨(Fin.cases B (Fin.cases R (Fin.cases X (fun _ => κ)))),fun _ => B⟩
  simp only [φ, BoundedGroundOrderCode_sat_l Z.1, BoundedGroundOrderCode_sat_l W.1] at tr
  exact tr


set_predicate BoundedMatchHead / boundedMatchHeadCode (B R z p a i F) in M using (Extensional M) :=
  ⟪∃ r ∈ B, (∀ x y, Entry_d(x,y,r) →
      Entry_d(x,y,p) ∨ (Formula.satisfies_extensionalEq_iff_eq(x,a) ∧
        Formula.satisfies_extensionalEq_iff_eq(y,i))) ∧
    ∀ D, rd_entry0_sat_l(a,D,F) → DenseOpen(B,R,z,D) → r ∈ D⟫

set_predicate BoundedMatches / BoundedMatchesCode (B R z p i F κ A) in M using (Extensional M) :=
  ⟪∀ a, a ∈ A ↔ a ∈ κ ∧ BoundedMatchHead(B,R,z,p,a,i,F)⟫

include el Z W in
private theorem BoundedMatchesTr {B R z p i F κ A : M.Domain} : BoundedMatches (M := M) B R z p i F κ A ↔
    BoundedMatches (M := N) (j B) (j R) (j z) (j p) (j i) (j F) (j κ) (j A) := by
  let φ : Formula 1 8 := BoundedMatchesCode (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
  have tr := el φ (by simp -implicitDefEqProofs [φ]) ⟨(Fin.cases B (Fin.cases R (Fin.cases z (Fin.cases p (Fin.cases i (Fin.cases F (Fin.cases κ (fun _ => A)))))))),fun _ => B⟩
  simp only [φ, BoundedMatchesCode_sat_l Z.1, BoundedMatchesCode_sat_l W.1] at tr
  exact tr



variable (C : M.Models ZFC) {κ U X L Letters J B R z i : M.Domain} (μ : Nm_measure_d κ U)
local_alias "Z₀" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z₀)
local_alias "N₀" => KY.ultrapowerGround C μ
local_alias "W₀" => ZFC.models_zf_l (nu_models_zfc_l C (Nm_measure_d.ultra μ))
local_alias "f" => KY.diag C μ
local_alias "ef" => KY.diagElementary C μ

variable (lim : M.IsLimitOrdinal κ) (large : M.mem X U) (low : M.mem L κ) (labSub : M.MemberSubset Letters L)
    (small : ∀ A, M.mem A J ↔ KaplanSmall_d κ X A)
    (pool : ∀ p, M.mem p B ↔ KapCondition_d I X Letters J p)
    (rel : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (zero : ¬ M.mem z B)

include lim large low labSub small pool rel zero μ
theorem boundedReadHead {A q F : M.Domain}
    (qb : M.mem q B) (au : M.mem A U) (row : HeadRow (M := M) B R z A q i F) :
    ∃ p, Below_d M B R z p q ∧ ∃ T, M.mem T U ∧
      BoundedMatches (M := M) B R z p i F κ T := by
  let Z := Z₀
  have ord := lim.1
  obtain ⟨s,cut,test⟩ := criticalSeed C μ ord
  have mem (x y : M.Domain) := em_member_l (N := N₀) (f) ef x y
  have edge (x y t : M.Domain) := em_entry_l (N := N₀) Z₀.1 W₀.1 (f) ef x y t
  have ground : BoundedGroundOrder (M := M) B R X κ :=
    ⟨μ.ultra.1.1 X large,fun _ hx _ ha =>
      KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ord.mem hx) (ord.mem ha),
      fun _ _ _ _ e => ((rel _ _).mp e).2.2⟩
  obtain ⟨xk,cmp,ext⟩ := (BoundedGroundOrderTr Z₀ W₀ ef).mp ground
  obtain ⟨r,⟨rq,write,tail⟩,dense⟩ := (HeadRowTr Z₀ W₀ ef).mp row s
    ((test A (μ.ultra.1.1 A au)).mpr au)
  obtain ⟨p,pb,trace⟩ := headTrace C μ ord pool small large cut test rq.1
  have qp : M.MemberSubset q p := Native.subOfEntry Z ((pool q).mp qb).1.1.1
    (fun x y h => (trace x y).mpr (Native.entryOfSub
      (ext r rq.1 (f q) ((mem q B).mp qb) rq.2.2) ((edge x y q).mp h)))
  have pq := (rel p q).mpr ⟨pb,qb,qp⟩
  obtain ⟨bounds,fn,_⟩ := (SafetyTr Z₀ W₀ ef).mp (safety Z₀ pool small) r rq.1
  obtainₛ T,hT := ⟪a ∈ κ | BoundedMatchHead(B,R,z,p,a,i,F)⟫
  have matched : BoundedMatches (M := M) B R z p i F κ T := hT
  refine ⟨p,⟨pb,fun e => zero (e ▸ pb),pq⟩,T,(test T (fun a h => ((hT a).mp h).1)).mp
    (((BoundedMatchesTr Z₀ W₀ ef).mp matched s).mpr ⟨cut.high,r,rq.1,?_,dense⟩),matched⟩
  intro x y h
  obtain ⟨xX,yL⟩ := bounds x y h
  rcases cmp x (xk x xX) s cut.high with eq|xs|sx
  · subst x
    exact .inr ⟨rfl,fn s _ _ h write⟩
  · obtain ⟨a,_,rfl⟩ := (cut.exactImage x).mp xs
    have imageSub : (N₀).MemberSubset (f Letters) (f L) := by
      let φ : Formula 1 2 := .subset (.bound 0) (.bound 1)
      have tr := ef φ (by simp -implicitDefEqProofs [φ]) ⟨(Fin.cases Letters (fun _ => L)),fun _ => L⟩
      simp only [φ, Formula.satisfies_subset_iff] at tr
      exact tr.mp labSub
    obtain ⟨b,_,rfl⟩ := (pred C μ ord low y).mp (imageSub y yL)
    exact .inl ((edge a b p).mp ((trace a b).mpr h))
  · exact .inl (Native.entryOfSub
      (ext (f p) ((mem p B).mp pb) (f q) ((mem q B).mp qb) ((edge p q R).mp pq)) (tail x y h sx))

theorem boundedFusionOfHead
    (singletonSmall : Id_nonprincipal_d X J)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (hi : M.mem i Letters) (head : HeadFusion Z₀ B R z κ U i) :
    Fusion Z₀ B R z κ U i := by
  intro F t tb tn
  obtain ⟨q,qt,A,au,row⟩ := head F t tb tn
  obtain ⟨p,pq,T,tu,tests⟩ := boundedReadHead C μ lim large low labSub small pool rel zero qt.1 au row
  have pt := (rel p t).mpr ⟨pq.1,tb,fun v hv =>
    ((rel p q).mp pq.2.2).2.2 v (((rel q t).mp qt.2.2).2.2 v hv)⟩
  obtain ⟨d,dJ,dom⟩ := ((pool p).mp pq.1).2
  obtain ⟨Club,hc,avoid⟩ := ((small d).mp dJ).2.1
  have cu := normalMeasure_contains_club C lim μ hc
  obtain ⟨D,du,dX,dC⟩ := μ.ultra.1.2.2.2 X Club large cu
  obtain ⟨Y,yu,yD,yT⟩ := μ.ultra.1.2.2.2 D T du tu
  refine ⟨p,⟨pq.1,pq.2.1,pt⟩,Y,yu,fun a ha => ?_⟩
  obtain ⟨w,write,rd⟩ := kaplanWrite_exists Z₀ pool rel zero singletonSmall unionSmall
    pq.1 (dX a (yD a ha)) hi (fun b e => avoid a ((dom a).mpr ⟨b,e⟩) (dC a (yD a ha)))
  obtain ⟨_,r,rb,into,good⟩ := (tests a).mp (yT a ha)
  have sub : M.MemberSubset r w := Native.subOfEntry Z₀ ((pool r).mp rb).1.1.1
    (fun x y e => (rd x y).mpr (into x y e))
  refine ⟨w,write,fun D' aD opn => opn.2 r (good D' aD opn) w ?_⟩
  exact ⟨write.1.1,write.1.2.1,(rel w r).mpr ⟨write.1.1,rb,sub⟩⟩

#print axioms boundedReadHead
#print axioms boundedFusionOfHead
end K7.Seed

set_option autoImplicit false

namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open LargeCardinal Ideal InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

theorem kaplanBoundedHeadPool_small (ZC : M.Models ZFC)
    {ω L Letters κ X J B a ν : M.Domain}
    (hw : M.IsOmega ω) (wν : M.mem ω ν) (lν : M.mem L ν) (labSub : M.MemberSubset Letters L)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ν)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ν)
    (ha : M.mem a ν)
    (ok : M.IsOrdinal κ) (ak : M.mem a κ) (coord : M.MemberSubset X κ)
    (pool : ∀ p, M.mem p B ↔ KapCondition_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) X Letters J p) :
    ∃ T μ, M.mem μ ν ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) T μ ∧
      ∀ p, M.mem p T ↔ M.mem p B ∧ KaplanHeadOnly_d a p := by
  let Z := ZFC.models_zf_l ZC
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  let oν := reg.isCardinal.1
  obtain ⟨s,hsν,as⟩ := reg.isLimitOrdinal.2.2 a ha
  obtain ⟨V,hV⟩ := ZF.v_exists_l I Z oν
  obtainₛ W,hW := ⟪s × L⟫ using I
  obtainₛ P,hP := ⟪𝒫(W)⟫
  obtainₛ T,hT := ⟪p ∈ B | KaplanHeadOnly_d(a, p)⟫
  have wV := ZF.v_product_mem_l I Z hV reg.isLimitOrdinal
    (ZF.v_ordinal_mem_l I Z hV hsν) (ZF.v_ordinal_mem_l I Z hV lν) hW
  have pV := v_power_mem_l I hV reg.isLimitOrdinal wV hP
  have sub : M.MemberSubset T P := by
    intro p hp
    obtain ⟨pB,head⟩ := (hT p).mp hp
    have cap := (pool p).mp pB
    apply (hP p).mpr
    intro x hx
    obtain ⟨b,i,pair⟩ := cap.1.1.1 x hx
    have e : Entry_d M b i p := ⟨x,pair,hx⟩
    have mems := cap.1.2 b i e
    have hbs : M.mem b s := by
      rcases ok.compare_eq_l Z.1 (coord b mems.1) ak with he | h | h
      · exact he.symm ▸ as
      · exact (oν.mem hsν).transitive a as b h
      · exact (head b i e h).elim
    exact (hW x).mpr ⟨b,hbs,i,labSub i mems.2,pair⟩
  obtain ⟨μ,hμ,small⟩ := ZFC.inaccessible_member_small_l ZC hw wν reg strong hV
    (v_subset_mem_l I hV pV sub)
  exact ⟨T,μ,hμ,small,hT⟩

end Karagila7.Native


/-! The one-stage head-densification operation of Kaplan's fusion lemma.
The tail gets stronger; not a single coordinate at or below the cutoff
changes. All head tests and tail graphs are actual ground-model sets. -/
set_option autoImplicit false

namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open LargeCardinal Ideal InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private set_predicate BfitsHead_d / bfitsHead_m (B a D h t) in M :=
  ⟪∃ r ∈ D, r ∈ B ∧ h ⊆ r ∧
    ∀ x y, a ∈ x → (Entry_d(x, y, r) ↔ Entry_d(x, y, t))⟫

private set_predicate BmeetsHead_d / bmeetsHead_m (B a D I j t) in M :=
  ⟪∀ h, rd_entry0_sat_l(h, j, I) → BfitsHead_d(B, a, D, h, t)⟫

theorem kaplanBoundedHeadDensify (ZC : M.Models ZFC)
    {ω L Letters κ X J B R z a ν p D : M.Domain}
    (hw : M.IsOmega ω) (hwκ : M.mem ω κ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (localReg : ∀ γ, M.mem γ X → M.mem ω γ ∧
      M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ)
    (vStrong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ν)
    (vX : M.mem ν X) (av : M.mem a ν) (lν : M.mem L ν) (labSub : M.MemberSubset Letters L)
    (nearest : ∀ γ, M.mem γ X → M.mem a γ → γ = ν ∨ M.mem ν γ)
    (coord : M.MemberSubset X κ)
    (hJ : ∀ D, M.mem D J ↔ KaplanSmall_d κ X D)
    (pool : ∀ p, M.mem p B ↔ KapCondition_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) X Letters J p)
    (rel : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (hz : ¬ M.mem z B)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (hp : M.mem p B)
    (dense : K7.Seed.DenseOpen (M := M) B R z D) :
    ∃ q, Below_d M B R z q p ∧
      (∀ x y, Entry_d M x y q → ¬ M.mem a x → Entry_d M x y p) ∧
      DenseAtCut B R z D a q := by
  classical
  let Z := ZFC.models_zf_l ZC
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  let ok := reg.isCardinal.1
  have vκ := coord ν vX
  have ak := ok.transitive ν vκ a av
  have vr := (localReg ν vX).2
  have below {u v : M.Domain} (uB : M.mem u B) (vB : M.mem v B) (sub : M.MemberSubset v u) :
      Below_d M B R z u v := ⟨uB,fun eq => hz (eq ▸ uB),(rel u v).mpr ⟨uB,vB,sub⟩⟩
  have sub_of_entry {u v : M.Domain} (vB : M.mem v B)
      (ent : ∀ x y, Entry_d M x y v → Entry_d M x y u) : M.MemberSubset v u := by
    intro w hw
    obtain ⟨x,y,hxy⟩ := ((pool v).mp vB).1.1.1 w hw
    obtain ⟨w',hxy',memw'⟩ := ent x y ⟨w,hxy,hw⟩
    exact (I.unique hxy' hxy) ▸ memw'
  obtain ⟨h₀,t₀,h₀B,t₀B,hread,tread⟩ := kaplanSplit Z (a := a) hJ pool hp
  obtain ⟨H,μ,μν,⟨E,Ei⟩,hH⟩ := kaplanBoundedHeadPool_small ZC hw (localReg ν vX).1 lν labSub vr vStrong
    av ok ak coord pool
  obtainₛ T,hT := ⟪t ∈ B | t₀ ⊆ t ∧ ∀ x y, Entry_d(x, y, t) → a ∈ x⟫
  have t₀T : M.mem t₀ T := (hT t₀).mpr ⟨t₀B,fun _ h => h,fun x y xy => ((tread x y).mp xy).2⟩
  have tailOf {t} (ht : M.mem t T) x y xy := ((hT t).mp ht).2.2 x y xy
  have tail_ext {h t : M.Domain} (hB : M.mem h B) (head : KaplanHeadOnly_d a h)
      (tT : M.mem t T) :
      ∃ q, M.mem q B ∧ M.MemberSubset h q ∧ M.MemberSubset t q ∧
      ∀ x y, Entry_d M x y q ↔ Entry_d M x y h ∨ Entry_d M x y t := by
    obtain ⟨q,qB,dom,entry⟩ := kaplanMerge_exists Z pool unionSmall hB ((hT t).mp tT).1
      (fun x y y' hy hy' => (head x y hy (tailOf tT x y' hy')).elim)
    exact ⟨q,qB,fun w hw => (dom w).mpr (Or.inl hw),fun w hw => (dom w).mpr (Or.inr hw),entry⟩
  have transferDense {h t} (hH₀ : M.mem h H) (tT : M.mem t T) :
      ∃ u, M.mem u T ∧ M.MemberSubset t u ∧ BfitsHead_d B a D h u := by
    obtain ⟨hB,honly⟩ := (hH h).mp hH₀
    obtain ⟨v,vB,hv,tv,_⟩ := tail_ext hB honly tT
    obtain ⟨r,rD,rv⟩ := dense.1 v vB (fun eq => hz (eq ▸ vB))
    have vr := ((rel r v).mp rv.2.2).2.2
    obtain ⟨_,u,_,uB,_,readU⟩ := kaplanSplit Z (a := a) hJ pool rv.1
    have tu : M.MemberSubset t u := sub_of_entry ((hT t).mp tT).1
      (fun x y xy => (readU x y).mpr ⟨let ⟨w,wc,wm⟩ := xy
        ⟨w,wc,vr w (tv w wm)⟩,tailOf tT x y xy⟩)
    exact ⟨u,(hT u).mpr ⟨uB,fun w hw => tu w (((hT t).mp tT).2.1 w hw),
      fun x y xy => ((readU x y).mp xy).2⟩,tu,
      r,rD,rv.1,fun w hw => vr w (hv w hw),fun x y ax =>
        ⟨fun e => (readU x y).mpr ⟨e,ax⟩,fun e => ((readU x y).mp e).1⟩⟩
  have transferOpen {h t u} (hu : M.mem u T) (tu : M.MemberSubset t u)
      (fits : BfitsHead_d B a D h t) : BfitsHead_d B a D h u := by
    obtain ⟨r,rD,rB,hr,readR⟩ := fits
    obtain ⟨s,_,sB,_,hs,_⟩ := kaplanSplit Z (a := a) hJ pool rB
    obtain ⟨v,vB,sv,uv,rd⟩ := tail_ext sB (fun x y xy => ((hs x y).mp xy).2) hu
    have rv : M.MemberSubset r v := sub_of_entry rB (fun x y xy => by
      by_cases ax : M.mem a x
      · obtain ⟨w,wc,wm⟩ := (readR x y ax).mp xy
        exact ⟨w,wc,uv w (tu w wm)⟩
      · exact (rd x y).mpr (Or.inl ((hs x y).mpr ⟨xy,ax⟩)))
    refine ⟨v,dense.2 r rD v (below vB rB rv),vB,fun w hw => rv w (hr w hw),fun x y ax => ?_⟩
    exact (rd x y).trans ⟨fun h => h.resolve_left (fun e => ((hs x y).mp e).2 ax),Or.inr⟩
  obtainₛ P,hP := ⟪𝒫(T)⟫
  let ρ : Env M 5 := ⟨fun i => [E,D,a,B,T].get i,fun _ => B⟩
  let φ : BinarySchema 5 := { code := closedₛ .forallE (.iff (.mem .newest (.bound 1)) (.conj
      (.mem .newest (.bound 7)) (bmeetsHead_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest))) }
  have form j A : φ.denote ρ j A ↔ ∀ t, M.mem t A ↔ M.mem t T ∧ BmeetsHead_d B a D E j t := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_conj_iff,bmeetsHead_sat_l Z.1]
    rfl
  obtain ⟨F,hF,rows⟩ := ZFC.uniformize_formula_l I ZC φ ρ (X := μ) (Y := P) (fun j _ => by
    obtainₛ A,hA := ⟪t ∈ T | BmeetsHead_d(B,a,D,E,j,t)⟫
    exact ⟨A,(hP A).mpr (fun t ht => ((hA t).mp ht).1),(form j A).mpr hA⟩)
  have fnF := fn0_of_function_l K hF
  have cl l G (hμ : l = μ ∨ M.mem l μ) (fn : Fn0_d l T G)
      (chain : ∀ i j p q, Rd_entry_d i p G → Rd_entry_d j q G →
        M.mem i j → M.MemberSubset p q) :
      ∃ u, M.mem u T ∧ M.MemberSubset t₀ u ∧ ∀ i p, Rd_entry_d i p G → M.MemberSubset p u := by
    have lv : M.mem l ν := hμ.elim (fun eq => eq ▸ μν) (fun e => vr.isCardinal.1.transitive μ μν l e)
    have lκ := ok.transitive ν vκ l lv
    let ol := vr.isCardinal.1.mem lv
    have fB := fn0_of_function_l K ((fn0_function_l K fn).mono_target_l I
      (fun t ht => ((hT t).mp ht).1))
    have stage γ (hγ : M.mem γ X) :
        M.mem l γ ∨ ∀ j p x y, Rd_entry_d j p G → Entry_d M x y p → ¬ M.mem x γ := by
      by_cases ll : M.mem l γ
      · exact Or.inl ll
      · refine Or.inr (fun j p x y jp xy xγ => ll ?_)
        have ax := tailOf (fn.bound_l jp).2 x y xy
        have aγ := ((localReg γ hγ).2.isCardinal.1).transitive x xγ a ax
        exact (nearest γ hγ aγ).elim (fun eq => eq.symm ▸ lv)
          (fun vg => ((localReg γ hγ).2.isCardinal.1).transitive ν vg l lv)
    have compat (i j p q x y y' : M.Domain) (ip : Rd_entry_d i p G) (jq : Rd_entry_d j q G)
        (ep : Entry_d M x y p) (eq : Entry_d M x y' q) : y = y' := by
      rcases ol.compare_eq_l Z.1 (fn.bound_l ip).1 (fn.bound_l jq).1 with he | ij | ji
      · subst j
        have e := fn.2.2 i (fn.bound_l ip).1 p (fn.bound_l ip).2 q (fn.bound_l jq).2 ip jq
        exact ((pool q).mp (fB.bound_l jq).2).1.1.2 x y y' (e ▸ ep) eq
      · obtain ⟨w,wc,wp⟩ := ep
        exact ((pool q).mp (fB.bound_l jq).2).1.1.2 x y y' ⟨w,wc,chain i j p q ip jq ij w wp⟩ eq
      · obtain ⟨w,wc,wq⟩ := eq
        exact ((pool p).mp (fB.bound_l ip).2).1.1.2 x y y' ep ⟨w,wc,chain j i q p jq ip ji w wq⟩
    obtain ⟨v,vB,vu⟩ := kaplanTailUnion_exists ZC hw hwκ reg localReg hJ pool lκ stage fB compat
    obtain ⟨u,uB,um,ue⟩ := kaplanMerge_exists Z pool unionSmall t₀B vB (fun x y y' xy xy' => by
      obtain ⟨j,p,e,ep⟩ := (vu x y').mp xy'
      obtain ⟨w,wc,wm⟩ := xy
      exact ((pool p).mp (fB.bound_l e).2).1.1.2 x y y'
        ⟨w,wc,((hT p).mp (fn.bound_l e).2).2.1 w wm⟩ ep)
    exact ⟨u,(hT u).mpr ⟨uB,fun w hw => (um w).mpr (Or.inl hw),fun x y xy =>
      ((ue x y).mp xy).elim (fun e => ((tread x y).mp e).2)
        (fun e => let ⟨_,_,jp,ep⟩ := (vu x y).mp e; tailOf (fn.bound_l jp).2 x y ep)⟩,
      fun w hw => (um w).mpr (Or.inl hw),fun j p jp =>
        sub_of_entry (fB.bound_l jp).2 (fun x y xy => (ue x y).mpr (Or.inr ((vu x y).mpr ⟨j,p,jp,xy⟩)))⟩
  obtain ⟨t,tT,t₀t,meet⟩ := ordinal_dense_intersection ZC
    (vr.isCardinal.1.mem μν) t₀T fnF
      (fun j A jA t ht => by
        by_cases h : ∃ h, Rd_entry_d h j E
        · obtain ⟨h,eh⟩ := h
          obtain ⟨v,vT,tv,fits⟩ := transferDense (Ei.1.input_mem_of_pairMember eh) ht
          exact ⟨v,vT,tv,((form j A).mp (rows j A jA) v).mpr ⟨vT,fun h' eh' =>
            (Ei.2 h h' j eh eh') ▸ fits⟩⟩
        · exact ⟨t,ht,fun _ e => e,((form j A).mp (rows j A jA) t).mpr ⟨ht,fun h' eh' =>
            (h ⟨h',eh'⟩).elim⟩⟩)
      (fun j A jA t u tA uT tu => by
        have ht := ((form j A).mp (rows j A jA) t).mp tA
        exact ((form j A).mp (rows j A jA) u).mpr
          ⟨uT,fun h e => transferOpen uT tu (ht.2 h e)⟩)
      cl
  obtain ⟨q,qB,hq,tq,readQ⟩ := tail_ext h₀B (fun x y xy => ((hread x y).mp xy).2) tT
  have pq : M.MemberSubset p q := sub_of_entry hp (fun x y xy => by
    by_cases ax : M.mem a x
    · obtain ⟨w,wc,wm⟩ := (tread x y).mpr ⟨xy,ax⟩
      exact ⟨w,wc,tq w (t₀t w wm)⟩
    · obtain ⟨w,wc,wm⟩ := (hread x y).mpr ⟨xy,ax⟩
      exact ⟨w,wc,hq w wm⟩)
  have qt x y (ax : M.mem a x) : Entry_d M x y q ↔ Entry_d M x y t :=
    (readQ x y).trans ⟨fun h => h.elim (fun eh => (((hread x y).mp eh).2 ax).elim) id,Or.inr⟩
  refine ⟨q,below qB hp pq,fun x y xy ax => ((readQ x y).mp xy).elim
    (fun e => ((hread x y).mp e).1) (fun e => (ax (tailOf tT x y e)).elim),fun s cut => ?_⟩
  obtain ⟨h,_,hB,_,sh,_⟩ := kaplanSplit Z (a := a) hJ pool cut.1.1
  have h' := (hH h).mpr ⟨hB,fun x y e => ((sh x y).mp e).2⟩
  obtain ⟨j,hj,hjE⟩ := Ei.1.2.2 h h'
  obtain ⟨A,_,jA⟩ := fnF.2.1 j hj
  obtain ⟨r,rD,rB,hr,rt⟩ := (((form j A).mp (rows j A jA) t).mp (meet j A jA)).2 h hjE
  have sr := sub_of_entry cut.1.1 (u := r) (fun x y xy => by
    by_cases ax : M.mem a x
    · exact (rt x y ax).mpr ((qt x y ax).mp (cut.2 x y xy ax))
    · obtain ⟨w,wc,wm⟩ := (sh x y).mpr ⟨xy,ax⟩
      exact ⟨w,wc,hr w wm⟩)
  exact ⟨r,⟨below rB qB (fun w hw => sr w (((rel s q).mp cut.1.2.2).2.2 w hw)),
    fun x y xy ax => (qt x y ax).mpr ((rt x y ax).mp xy)⟩,
    below rB cut.1.1 sr,rD⟩

end Karagila7.Native


/-! The actual Kaplan history from one normal measure. The local closure
input of the history runner is now discharged by the nowhere-stationary
diagonal union argument in the same model. -/
set_option autoImplicit false

namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open LargeCardinal Ideal InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

theorem kaplanBoundedActualHistory (ZC : M.Models ZFC)
    {ω L Letters κ U X J B R z p : M.Domain}
    (hw : M.IsOmega ω) (ok : M.IsOrdinal κ) (hwκ : M.mem ω κ)
    (m : Nm_measure_d κ U)
    (hX : ∀ γ, M.mem γ X ↔ M.mem γ κ ∧ M.mem ω γ ∧
      M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ∧
      M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ)
    (belowLabel : ∀ γ, M.mem γ X → M.mem L γ)
    (labSub : M.MemberSubset Letters L)
    (hJ : ∀ D, M.mem D J ↔ KaplanSmall_d κ X D)
    (pool : ∀ p, M.mem p B ↔ KapCondition_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) X Letters J p)
    (rel : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (hz : ¬ M.mem z B)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (pB : M.mem p B)
    (F : Nu_rep_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ) :
    ∃ G, Fn0_d κ B G ∧ ∀ i q, Rd_entry_d i q G → KaplanRunCandidate_d B R z F.graph p i G q := by
  let Z := ZFC.models_zf_l ZC
  let I := kp_pair_l (ZF.modelsKP Z)
  have meas : Measurable_d I κ :=
    ⟨ed_cardinal_l I Z ok m.ultra m.nonprincipal m.complete,ω,U,hw,hwκ,m.ultra,m.nonprincipal,m.complete⟩
  have reg := meas.regular_l I Z
  obtain ⟨X',_,hX',unbounded'⟩ := nm_inaccessible_reflect_l ZC hw hwκ reg (meas.strong_limit_l I ZC)
    m.ultra m.nonprincipal m.complete m.normal
  have eq : X' = X := Z.1.eq_of_same_members X' X (fun x => (hX' x).trans (hX x).symm)
  have unbounded : ∀ a, M.mem a κ → ∃ ν, M.mem ν X ∧ M.mem a ν := eq ▸ unbounded'
  have coords : M.MemberSubset X κ := fun x hx => ((hX x).mp hx).1
  have localReg x (hx : M.mem x X) : M.mem ω x ∧ M.IsRegularCardinal I x := ⟨((hX x).mp hx).2.1,((hX x).mp hx).2.2.1⟩
  have one i D t (iκ : M.mem i κ) (tB : M.mem t B) (dense : K7.Seed.DenseOpen (M := M) B R z D) :
      ∃ q, Below_d M B R z q t ∧ (∀ x y, Entry_d M x y q → ¬ M.mem i x → Entry_d M x y t) ∧
        DenseAtCut B R z D i q := by
    obtainₛ A,hA := ⟪γ ∈ X | i ∈ γ⟫
    obtain ⟨x,hx,ix⟩ := unbounded i iκ
    obtain ⟨ν,hν,least⟩ := ok.wellOrder.least A (fun γ hγ => coords γ ((hA γ).mp hγ).1)
      ⟨x,(hA x).mpr ⟨hx,ix⟩⟩
    obtain ⟨νX,iν⟩ := (hA ν).mp hν
    have near γ (γX : M.mem γ X) (iγ : M.mem i γ) : γ = ν ∨ M.mem ν γ :=
      (least γ ((hA γ).mpr ⟨γX,iγ⟩)).imp (fun he => (Z.1.eq_of_same_members ν γ he).symm) id
    exact kaplanBoundedHeadDensify ZC hw hwκ reg localReg ((hX ν).mp νX).2.2.2 νX iν (belowLabel ν νX) labSub near
      coords hJ pool rel hz unionSmall tB dense
  have closure : FrozenPrefixClosure κ B p :=
    fun δ G dκ fn base mono freeze =>
      kaplanFreezeUnion ZC hw hwκ reg localReg hJ pool (ok.mem dκ) pB fn base mono
        (fun i q x y e xy ix => (freeze i q x y e xy ix).imp id
          (fun ⟨j,ji,r,jr,er⟩ => ⟨j,r,ji,jr,er⟩))
  exact kaplanHistory_exists ZC ok pB (fun q qB => ((pool q).mp qB).1.1.1) rel one closure F

end Karagila7.Native

set_option autoImplicit false

namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open LargeCardinal Ideal InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

theorem kaplanBoundedHeadLaw_actual (ZC : M.Models ZFC)
    {ω L Letters κ U X J : M.Domain} (hw : M.IsOmega ω) (ok : M.IsOrdinal κ)
    (hwκ : M.mem ω κ) (m : Nm_measure_d κ U)
    (hX : ∀ γ, M.mem γ X ↔ M.mem γ κ ∧ M.mem ω γ ∧
      M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ ∧
      M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ)
    (belowLabel : ∀ γ, M.mem γ X → M.mem L γ)
    (labSub : M.MemberSubset Letters L)
    (hJ : ∀ D, M.mem D J ↔ KaplanSmall_d κ X D) :
    KM7.KaplanHeadLaw ZC X J Letters κ := by
  let Z := ZFC.models_zf_l ZC
  let I := kp_pair_l (ZF.modelsKP Z)
  have meas : Measurable_d I κ :=
    ⟨ed_cardinal_l I Z ok m.ultra m.nonprincipal m.complete,ω,U,hw,hwκ,m.ultra,m.nonprincipal,m.complete⟩
  have reg := meas.regular_l I Z
  have localReg γ (γX : M.mem γ X) : M.mem ω γ ∧ M.IsRegularCardinal I γ :=
    ⟨((hX γ).mp γX).2.1,((hX γ).mp γX).2.2.1⟩
  obtain ⟨X',J',e,hX',hJ',_,_,_,un,_⟩ := kaplanActualGround_exists ZC hw ok hwκ m
  have ex : X' = X := Z.1.eq_of_same_members X' X (fun a => (hX' a).trans (hX a).symm)
  subst X'
  have ej : J' = J := Z.1.eq_of_same_members J' J (fun a => (hJ' a).trans (hJ a).symm)
  subst J'
  intro B R z pool rel hz _ F p hp _
  obtain ⟨G,fn,stage⟩ := kaplanBoundedActualHistory ZC hw ok hwκ m hX belowLabel labSub hJ pool rel hz un hp F
  exact kaplanFreezeFinish ZC (F := F) hw hwκ reg localReg hJ pool rel hz un hp fn
    (fun i q e => (stage i q e).1)
    (fun i j q r e f ij => (stage j r f).2.1 i ij q e)
    (fun i q x y e xy ix => ((stage i q e).2.2.1 x y xy ix).imp id
      (fun ⟨j,ji,r,jr,er⟩ => ⟨j,r,ji,jr,er⟩))
    (fun a q e => (stage a q e).2.2.2)

end Karagila7.Native



set_option autoImplicit false
namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel LargeCardinal Model.Forcing.Internal Karagila7.Native
universe u
variable {M : Structure.{u}}

theorem boundedFusionLawOfHead (C : M.Models ZFC) {X J ω L Letters κ U : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (ωκ : M.mem ω κ) (μ : Nm_measure_d κ U)
    (hX : let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
      ∀ α, M.mem α X ↔ M.mem α κ ∧ M.mem ω α ∧
        M.IsRegularCardinal I α ∧ M.IsStrongLimitCardinal I α)
    (lκ : M.mem L κ) (labSub : M.MemberSubset Letters L)
    (hJ : ∀ A, M.mem A J ↔ KaplanSmall_d κ X A)
    (head : KaplanHeadLaw C X J Letters κ) : KaplanFusionLaw C X J Letters κ U := by
  let Z := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨X',J',_,rX,rJ,large,_,_,un,_⟩ := kaplanActualGround_exists C hw ord ωκ μ
  have ex := C.1.eq_of_same_members X' X (fun a => (rX a).trans (hX a).symm)
  subst X'
  have ej := C.1.eq_of_same_members J' J (fun a => (rJ a).trans (hJ a).symm)
  subst J'
  have meas : Measurable_d I κ :=
    ⟨ed_cardinal_l I Z ord μ.ultra μ.nonprincipal μ.complete,
      ω,U,hw,ωκ,μ.ultra,μ.nonprincipal,μ.complete⟩
  have lim := (meas.regular_l I Z).isLimitOrdinal
  have single := kaplanSmall_singletons Z lim
    (fun γ hγ => ((hX γ).mp hγ).2.2.1.isLimitOrdinal) hJ
  intro B R z pool rel hz O i hi
  exact K7.Seed.boundedFusionOfHead C μ lim large lκ labSub hJ pool rel hz single un hi
    (kaplanHeadFusion_of_head_density C pool rel hz lim μ large single un hi
      (head B R z pool rel hz O))


end KM7


/-! The ground restriction is now the sole substantive external
classification input: existence, cell selection, and maximality are
proved using the actual projected forcing. -/
namespace K7.Native.Projection
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Model.Forcing.Internal
open LargeCardinal Ideal Karagila7.Native
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {P : GenericPresentation M} {X L J E r C A R f ω κ U b k u : M.Domain}

def FloorGroundExtends (F : Projection Z P X L J E r C A R f) (k u : M.Domain) : Prop :=
  let Q := F.strict.projected Z
  ∀ (kk uu : F.quotient.Domain), Q.Value k kk → Q.Value u uu →
    ∀ ν : F.quotient.Domain, Nm_measure_d kk ν → F.quotient.MemberSubset uu ν

theorem floorClassification_of_groundExtends (F : Projection Z P X L J E r C A R f)
    (hw : M.IsOmega ω) (ok : M.IsOrdinal κ) (hwκ : M.mem ω κ) (μ : Nm_measure_d κ U)
    (hX : ∀ α, M.mem α X ↔ M.mem α κ ∧ M.mem ω α ∧
      M.IsRegularCardinal I α ∧ M.IsStrongLimitCardinal I α)
    (hJ : ∀ D, M.mem D J ↔ KaplanSmall_d κ X D)
    (lκ : M.mem L κ) (labLo : ∀ x, M.mem x X → M.mem L x)
    (hb : P.G b) (empty : ∀ x, ¬ M.mem x b)
    (hk : Check_d M b κ k) (hu : Check_d M b U u)
    (ground : F.FloorGroundExtends ZC k u) : F.FloorClassification b k u := by
  let Z := ZFC.models_zf_l ZC
  let I := kp_pair_l (ZF.modelsKP Z)
  let Q := F.strict.projected Z
  have Csub : M.MemberSubset C L := fun i hi => ((F.cut.cut i).mp hi).elim (F.cut.named i)
    (fun eq => eq.symm ▸ F.cut.star)
  have cr : M.mem r C := (F.cut.cut r).mpr (.inr rfl)
  have meas : Measurable_d I κ := ⟨ed_cardinal_l I Z ok μ.ultra μ.nonprincipal μ.complete,
    ω,U,hw,hwκ,μ.ultra,μ.nonprincipal,μ.complete⟩
  have lim := (meas.regular_l I Z).isLimitOrdinal
  have single := kaplanSmall_singletons Z lim (fun γ hγ => ((hX γ).mp hγ).2.2.1.isLimitOrdinal) hJ
  obtain ⟨X',J',_,rX,rJ,large,_,_,un,_⟩ := kaplanActualGround_exists ZC hw ok hwκ μ
  have xeq := Z.1.eq_of_same_members X' X (fun a => (rX a).trans (hX a).symm)
  subst X'
  have jeq := Z.1.eq_of_same_members J' J (fun a => (rJ a).trans (hJ a).symm)
  subst J'
  have head := kaplanBoundedHeadLaw_actual ZC hw ok hwκ μ hX labLo Csub hJ
  have fusion := KM7.boundedFusionLawOfHead ZC hw ok hwκ μ hX lκ Csub hJ head
  have ambient := KM7.splitLawOfFusion ZC μ ok large fusion
  obtain ⟨K,rev,π⟩ := F.inverseGraph
  obtain ⟨qb,top⟩ := F.emptyTop hb empty rev
  have hz : ¬ M.mem A A := KP.mem_irrefl_d (ZF.modelsKP Z) A
  have src : Source Z Q X C J := ⟨F.pool,F.rel,hz⟩
  obtain ⟨j,jv,jf,ji⟩ := check_map_l Q.ord Z Q.gen qb
  intro kk uu kkv uuv ν nν
  have keq := qval_unique_l (jv κ k hk) kkv
  have ueq := qval_unique_l (jv U u hu) uuv
  have extendsU : ∀ x, F.quotient.mem x (j U) → F.quotient.mem x ν := fun x hx =>
    ground kk uu kkv uuv ν nν x (ueq ▸ hx)
  have boundC : M.MemberSubset C κ := fun i hi => ok.transitive L lκ i (Csub i hi)
  have regress a (ha : M.mem a X) c (hc : M.mem c C) :=
    (((hX a).mp ha).2.2.1.isCardinal.1).transitive L (labLo a ha) c (Csub c hc)
  obtain ⟨i,C₀,t₀,Y,hi,c₀,rd₀,yv,accept⟩ := normalSelectsCell Z src cr single un qb j jv ji jf
    (fun x hx => ((hX x).mp hx).1) boundC regress (keq.symm ▸ nν) large extendsU
  have top' p (hp : M.mem p A) : Entry_d M p b R := (F.rel p b).mpr ⟨hp,(Q.gen.proper b qb).1,fun x hx => (empty x hx).elim⟩
  obtain ⟨V,nV,generated⟩ := ambient Q.asKY F.pool F.rel hz Q.gen b k u qb top' hk hu kk uu kkv uuv i hi C₀ t₀ Y c₀ rd₀ yv
  have eqGen : K7.Generated kk uu Y V := generated
  have sub : F.quotient.MemberSubset V ν := by
    intro D hD
    obtain ⟨bound,B,hB,inside⟩ := (eqGen D).mp hD
    obtain ⟨T,hT,TB,TY⟩ := nν.ultra.1.2.2.2 B Y (ground kk uu kkv uuv ν nν B hB) accept
    exact nν.ultra.1.2.2.1 T D hT (fun x hx => inside x (TB x hx) (TY x hx)) bound
  have same := F.zf.1.eq_of_same_members V ν (fun x => ⟨sub x,nV.ultra.2.2 ν nν.ultra.1 nν.ultra.2.1 sub x⟩)
  exact ⟨i,C₀,t₀,Y,hi,c₀,rd₀,yv,same ▸ eqGen⟩

#print axioms floorClassification_of_groundExtends
end K7.Native.Projection

namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Model.Forcing.Internal
open LargeCardinal Karagila7.Native
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {X J ω L κ U : M.Domain}

/-- The exact remaining external input, stated for every actual
projected generic. A proof may use the restriction of each normal measure
to the minimal L[U] ground (Kaplan Thm 0.4), rather than assume the entire
normal-measure classification or an irrelevant iterated-ultrapower claim. -/
def PreparedGroundExtension (X L J κ U : M.Domain) : Prop :=
  ∀ (P : K7.GenericPresentation M), K7.Native.Source Z P X L J → ∀ b k u,
    P.G b → (∀ x, ¬ M.mem x b) → Check_d M b κ k → Check_d M b U u →
    ∀ E r C A R f, ∀ F : K7.Native.Projection Z P X L J E r C A R f,
      F.FloorGroundExtends ZC k u

theorem countableClassification_of_groundExtension
    (hw : M.IsOmega ω) (ok : M.IsOrdinal κ) (hwκ : M.mem ω κ) (μ : Nm_measure_d κ U)
    (hX : ∀ α, M.mem α X ↔ M.mem α κ ∧ M.mem ω α ∧
      M.IsRegularCardinal I α ∧ M.IsStrongLimitCardinal I α)
    (hJ : ∀ D, M.mem D J ↔ KaplanSmall_d κ X D)
    (low : M.mem L κ) (lb : ∀ x, M.mem x X → M.mem L x)
    (ground : PreparedGroundExtension ZC X L J κ U) :
    PreparedCountableFloorClassification ZC X L J ω κ U := by
  intro P src b k u hb empty hk hu E r C A R f F _
  exact F.floorClassification_of_groundExtends ZC hw ok hwκ μ hX hJ low lb hb empty hk hu
    (ground P src b k u hb empty hk hu E r C A R f F)

theorem finiteClassification_of_groundExtension
    (hw : M.IsOmega ω) (ok : M.IsOrdinal κ) (hwκ : M.mem ω κ) (μ : Nm_measure_d κ U)
    (hX : ∀ α, M.mem α X ↔ M.mem α κ ∧ M.mem ω α ∧
      M.IsRegularCardinal I α ∧ M.IsStrongLimitCardinal I α)
    (hJ : ∀ D, M.mem D J ↔ KaplanSmall_d κ X D)
    (ground : PreparedGroundExtension ZC X ω J κ U) :
    PreparedFloorClassification ZC X J ω κ U := by
  intro P src b k u hb empty hk hu E r C A R f F _
  exact F.floorClassification_of_groundExtends ZC hw ok hwκ μ hX hJ hwκ
    (fun x hx => ((hX x).mp hx).2.1) hb empty hk hu
    (ground P src b k u hb empty hk hu E r C A R f F)

#print axioms countableClassification_of_groundExtension
#print axioms finiteClassification_of_groundExtension
end KM7
