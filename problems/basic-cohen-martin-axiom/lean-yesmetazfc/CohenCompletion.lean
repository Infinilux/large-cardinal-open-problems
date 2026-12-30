import CohenRegularOpen
import YesMetaZFC.SetTheory.Card.FiniteChoice
import YesMetaZFC.SetTheory.FunctionRetraction

namespace BasicCohenNative
open YesMetaZFC.SetTheory InnerModel Definitional.Project Combinatorics
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate Separative_d / separative_m (P R) in M using Z,I :=
  ⟪∀ p∈P, ∀ q∈P, ¬ Formula.satisfies_orderedPairMem_iff(p,q,R) →
    ∃ r∈P, Formula.satisfies_orderedPairMem_iff(r,p,R) ∧ ¬ Compat_d(P,R,r,q)⟫
set_predicate Cone_d / cone_m (P R p U) in M using I :=
  ⟪∀ q, q∈U ↔ q∈P ∧ Formula.satisfies_orderedPairMem_iff(q,p,R)⟫

theorem coloring_separative {ω A two zero one P R : M.Domain} (hw : M.IsOmega ω)
    (hP : ∀ p, M.mem p P ↔ Fn_d I ω A two p)
    (hR : ReverseInclusion_d Z P R) (hTwo : ∀ k, M.mem k two ↔ k=zero ∨ k=one)
    (ne : zero≠one) : Separative_d Z P R := by
  intro p hp q hq hn
  classical
  obtain ⟨d,hd,hdp⟩ : ∃ d, M.mem d q ∧ ¬ M.mem d p := by
    apply Classical.byContradiction
    intro no
    exact hn ((hR.2 p q).mpr ⟨hp,hq,fun d hd => Classical.byContradiction (fun h => no ⟨d,hd,h⟩)⟩)
  have hpF := (hP p).mp hp
  have hqF := (hP q).mp hq
  obtain ⟨a,k,hak⟩ := hqF.1.1.1 d hd
  have haq : M.PairMember I a k q := ⟨d,hak,hd⟩
  have neq : ¬ M.PairMember I a k p := fun ⟨e,he,hep⟩ => hdp (I.unique he hak ▸ hep)
  have incompatible (r l : M.Domain) (hr : M.mem r P) (arl : M.PairMember I a l r) (nkl : l≠k) :
      ¬ Compat_d Z P R r q := by
    rintro ⟨s,hs,hsr,hsq⟩
    have sr := ((hR.2 s r).mp hsr).2.2
    have sq := ((hR.2 s q).mp hsq).2.2
    obtain ⟨d',hd',hd'r⟩ := arl
    exact nkl (((hP s).mp hs).1.1.2 a l k ⟨d',hd',sr d' hd'r⟩ ⟨d,hak,sq d hd⟩)
  by_cases ex : ∃ l, M.PairMember I a l p
  · obtain ⟨l,hal⟩ := ex
    exact ⟨p,hp,(hR.2 p p).mpr ⟨hp,hp,fun _ h => h⟩,incompatible p l hp hal (fun e => neq (e ▸ hal))⟩
  · have hkk := (hTwo k).mp (hqF.1.2 a k haq).2
    have ha := (hqF.1.2 a k haq).1
    obtain ⟨l,hl,hlk⟩ : ∃ l, M.mem l two ∧ l≠k := by
      rcases hkk with rfl|rfl
      · exact ⟨one,(hTwo one).mpr (Or.inr rfl),Ne.symm ne⟩
      · exact ⟨zero,(hTwo zero).mpr (Or.inl rfl),ne⟩
    obtain ⟨r,hr,sub,hal⟩ := ZF.fn_insert_l I Z hw hpF ha hl ex
    exact ⟨r,(hP r).mpr hr,(hR.2 r p).mpr ⟨(hP r).mpr hr,hp,sub⟩,incompatible r l ((hP r).mpr hr) hal hlk⟩

theorem cone_exists {P R p : M.Domain} (hR : PartialOrder_d Z P R)
    (sep : Separative_d Z P R) (hp : M.mem p P) :
    ∃ U, Cone_d Z P R p U ∧ RO_d Z P R U ∧ M.mem p U := by
  obtainₛ U,hU := ⟪q∈P | Formula.satisfies_orderedPairMem_iff(q,p,R)⟫ using I
  refine ⟨U,hU,⟨fun q hq => ((hU q).mp hq).1,fun q hq => ?_⟩,(hU p).mpr ⟨hp,hR.1 p hp⟩⟩
  constructor
  · intro h t ht htq
    exact ⟨t,(hU t).mpr ⟨ht,hR.2.2.1 t q p htq ((hU q).mp h).2⟩,hR.1 t ht⟩
  · intro hd
    refine (hU q).mpr ⟨hq,?_⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨r,hr,hrq,ncompat⟩ := sep q hq p hp no
    obtain ⟨s,hs,hsr⟩ := hd r hr hrq
    exact ncompat ⟨s,((hU s).mp hs).1,hsr,((hU s).mp hs).2⟩

set_predicate Positive_d / positive_m (L Lp) in M :=
  ⟪∀ U, U∈Lp ↔ U∈L ∧ ∃ p∈U,p∈U⟫
set_predicate InclusionOrder_d / inclusionorder_m (P R) in M using Z,I :=
  ⟪Formula.satisfies_isRelation_iff(R) ∧ ∀ p q, Formula.satisfies_orderedPairMem_iff(p,q,R) ↔
      p∈P ∧ q∈P ∧ p⊆q⟫

theorem inclusion_exists (P : M.Domain) : ∃ R, InclusionOrder_d Z P R ∧ PartialOrder_d Z P R := by
  obtainₛ Q,hQ := ⟪P × P⟫ using I
  obtainₛ R,hR := ⟪s∈Q | ∃ p q, kpair_sat_l(s,p,q) ∧ p∈P ∧ q∈P ∧ p⊆q⟫ using I
  have read p q : M.PairMember I p q R ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q := by
    constructor
    · rintro ⟨s,hpq,hs⟩
      obtain ⟨_,p',q',hcode,hp,hq,hsub⟩ := (hR s).mp hs
      obtain ⟨rfl,rfl⟩ := I.injective hpq hcode
      exact ⟨hp,hq,hsub⟩
    · rintro ⟨hp,hq,hsub⟩
      obtain ⟨s,hs⟩ := I.total p q
      exact ⟨s,hs,(hR s).mpr ⟨(hQ s).mpr ⟨p,hp,q,hq,hs⟩,p,q,hs,hp,hq,hsub⟩⟩
  refine ⟨R,⟨fun s hs => by obtain ⟨_,p,q,hcode,_,_,_⟩ := (hR s).mp hs; exact ⟨p,q,hcode⟩,read⟩,?_⟩
  exact ⟨fun p hp => (read p p).mpr ⟨hp,hp,fun _ h => h⟩,
    fun p q h => ⟨((read p q).mp h).1,((read p q).mp h).2.1⟩,
    fun p q r hp hq => (read p r).mpr ⟨((read p q).mp hp).1,((read q r).mp hq).2.1,
      fun x hx => ((read q r).mp hq).2.2 x (((read p q).mp hp).2.2 x hx)⟩,
    fun p q hp hq => Z.1.eq_of_same_members p q (fun x => ⟨((read p q).mp hp).2.2 x,((read q p).mp hq).2.2 x⟩)⟩

set_predicate RangeHit_d / rangehit_m (code U i) in M using I :=
  ⟪∃ p∈U, Formula.satisfies_orderedPairMem_iff(p,i,code)⟫
set_predicate LeastHit_d / leasthit_m (ω code U i) in M using Z,I :=
  ⟪i∈ω ∧ RangeHit_d(code,U,i) ∧ ∀ j∈i, ¬ RangeHit_d(code,U,j)⟫

/-- The completion is internally ccc, using least codes (not a choice
of representatives from an uncountable antichain). -/
theorem completion_ccc {ω A two zero one P R L Lp S : M.Domain} (hw : M.IsOmega ω)
    (hA : ∀ a, M.mem a A → M.MemberSubset a ω)
    (hP : ∀ p, M.mem p P ↔ Fn_d I ω A two p)
    (hR : ReverseInclusion_d Z P R) (order : PartialOrder_d Z P R)
    (hTwo : ∀ k, M.mem k two ↔ k=zero ∨ k=one) (ne : zero≠one)
    (hL : ∀ U, M.mem U L ↔ RO_d Z P R U) (hLp : Positive_d L Lp)
    (hS : InclusionOrder_d Z Lp S) :
    CCC_d Z ω Lp S ∧ ∃ m, CountableCentered_d Z ω Lp S m := by
  obtain ⟨code,hcode,agree⟩ := poset_code Z hw hA hP hTwo ne
  obtainₛ m,hm,read := ⟪U∈Lp ↦ i∈ω | LeastHit_d(ω,code,U,i)⟫ using I
  case total =>
    intro U hU
    obtain ⟨hUL,p,hp,_⟩ := (hLp U).mp hU
    obtain ⟨i,hi,hpi⟩ := hcode.2.2 p (((hL U).mp hUL).1 p hp)
    obtainₛ E,hE := ⟪i∈ω | RangeHit_d(code,U,i)⟫ using I
    obtain ⟨j,hj,hmin⟩ := (hw.isOrdinal (ZF.modelsKP Z)).least_eq_l Z.1
      (fun i hi => ((hE i).mp hi).1) ⟨i,(hE i).mpr ⟨hi,p,hp,hpi⟩⟩
    refine ⟨j,((hE j).mp hj).1,((hE j).mp hj).2,?_⟩
    intro k hk hhit
    have hkω := (hw.isOrdinal (ZF.modelsKP Z)).transitive j ((hE j).mp hj).1 k hk
    rcases hmin k ((hE k).mpr ⟨hkω,hhit⟩) with e|h
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) j (e ▸ hk)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) k
        ((hw.members_areOrdinals (ZF.modelsKP Z) k hkω).transitive j h k hk)
  case unique =>
    intro U _ i j hi hj
    rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 hi.1 hj.1 with e|h|h
    · exact e
    · exact (hj.2.2 i h hi.2.1).elim
    · exact (hi.2.2 j h hj.2.1).elim
  case bound => exact fun _ _ _ h => h.1
  refine ⟨?_,⟨m,hm,?_⟩⟩
  · intro E ant
    obtainₛ f,hf := ⟪m ↾ E⟫ using I
    refine ⟨f,hf.isSetFunctionFromTo hm ant.1,fun U V i hui hvi => ?_⟩
    obtain ⟨hUE,hui'⟩ := (hf.2 U i).mp hui
    obtain ⟨hVE,hvi'⟩ := (hf.2 V i).mp hvi
    obtain ⟨p,hp,hpi⟩ := ((read U i).mp hui').2.2.1
    obtain ⟨q,hq,hqi⟩ := ((read V i).mp hvi').2.2.1
    have hU := (hL U).mp ((hLp U).mp (ant.1 U hUE)).1
    have hV := (hL V).mp ((hLp V).mp (ant.1 V hVE)).1
    have hpP := hU.1 p hp
    have hqP := hV.1 q hq
    obtain ⟨r,hr,hpr,hqr⟩ := ZF.fn_union_l I Z hw ((hP p).mp hpP) ((hP q).mp hqP) (agree p q i hpi hqi)
    have hrP := (hP r).mpr hr
    have hrU := (ro_down Z order hU).2 p hp r hrP ((hR.2 r p).mpr ⟨hrP,hpP,hpr⟩)
    have hrV := (ro_down Z order hV).2 q hq r hrP ((hR.2 r q).mpr ⟨hrP,hqP,hqr⟩)
    obtainₛ W,hW := ⟪r∈U | r∈V⟫
    have hWLp := (hLp W).mpr ⟨(hL W).mpr (ro_meet Z order hU hV hW),r,(hW r).mpr ⟨hrU,hrV⟩,(hW r).mpr ⟨hrU,hrV⟩⟩
    exact ant.2 U hUE V hVE ⟨W,hWLp,(hS.2 W U).mpr ⟨hWLp,ant.1 U hUE,fun r hr => ((hW r).mp hr).1⟩,
      (hS.2 W V).mpr ⟨hWLp,ant.1 V hVE,fun r hr => ((hW r).mp hr).2⟩⟩
  · intro E hE finE i hi hsame
    classical
    by_cases ex : ¬ ∃ U, M.mem U E
    · have ro := ro_top Z order
      obtain ⟨e,he,heω⟩ := hw.1.1
      have ep := (hP e).mpr (ZF.fn_empty_l I Z hw he)
      exact ⟨P,(hLp P).mpr ⟨(hL P).mpr ro,e,ep,ep⟩,fun U hu => (ex ⟨U,hu⟩).elim⟩
    obtain ⟨U,hU⟩ : ∃ U, M.mem U E := Classical.byContradiction ex
    obtain ⟨n,hn,j,hj⟩ := finE
    obtain ⟨v,hv,back⟩ := ZF.injection_retract_l I Z hj (fun _ h => h) hU
    obtainₛ Q,hQ := ⟪n × P⟫ using I
    obtainₛ T,hT := ⟪t∈Q | ∃ j p U, kpair_sat_l(t,j,p) ∧ Formula.satisfies_orderedPairMem_iff(j,U,v) ∧
      p∈U ∧ Formula.satisfies_orderedPairMem_iff(p,i,code)⟫ using I
    have relation j p : M.PairMember I j p T ↔ M.mem j n ∧ M.mem p P ∧
        ∃ U, M.PairMember I j U v ∧ M.mem p U ∧ M.PairMember I p i code := by
      constructor
      · rintro ⟨t,ht,hTt⟩
        obtain ⟨htQ,j',p',U,hcode,hjU,hpU,hpi⟩ := (hT t).mp hTt
        obtain ⟨a,ha,b,hb,ht'⟩ := (hQ t).mp htQ
        obtain ⟨rfl,rfl⟩ := I.injective ht hcode
        obtain ⟨rfl,rfl⟩ := I.injective ht ht'
        exact ⟨ha,hb,U,hjU,hpU,hpi⟩
      · rintro ⟨hj,hp,U,hjU,hpU,hpi⟩
        obtain ⟨t,ht⟩ := I.total j p
        exact ⟨t,ht,(hT t).mpr ⟨(hQ t).mpr ⟨j,hj,p,hp,ht⟩,j,p,U,ht,hjU,hpU,hpi⟩⟩
    obtain ⟨g,hg,gsub⟩ := ZF.finite_choice_l I Z hw hn (R:=T) (Y:=P) (by
      intro j hj
      obtain ⟨U,hu,hju⟩ := hv.2.2 j hj
      obtain ⟨p,hp,hpi⟩ := ((read U i).mp (hsame U hu)).2.2.1
      have hpP := ((hL U).mp ((hLp U).mp (hE U hu)).1).1 p hp
      exact ⟨p,hpP,(relation j p).mpr ⟨hj,hpP,U,hju,hp,hpi⟩⟩)
    obtainₛ F,hF := ⟪ranₛ(g)⟫
    have gF : M.IsSetFunctionFromTo I g n F := ⟨hg.1,hg.2.1,fun j hj => (hg.2.2 j hj).imp
      fun p hp => ⟨(hF p).mpr ⟨j,hp.2⟩,hp.2⟩⟩
    have fF : Finite_d I ω F := ZF.finite_image_l I Z hw
      ⟨n,hn,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ gF
      (fun p hp => ((hF p).mp hp).imp fun j hj => ⟨hg.input_mem_of_pairMember hj,hj⟩)
    have fcode p (hp : M.mem p F) : M.PairMember I p i code := by
      obtain ⟨j,t,ht,hgt⟩ := (hF p).mp hp
      have htp := (relation j p).mp ⟨t,ht,gsub t hgt⟩
      obtain ⟨_,_,U,_,_,hpi⟩ := htp
      exact hpi
    have fP : M.MemberSubset F P := fun p hp => hcode.input_mem_of_pairMember (fcode p hp)
    obtainₛ r,hr := ⟪⋃F⟫
    have finiteR := ZF.finite_union_family_l I Z hw fF (fun p hp => ((hP p).mp (fP p hp)).2) hr
    have parts (x k : M.Domain) : M.PairMember I x k r ↔ ∃ p, M.mem p F ∧ M.PairMember I x k p := by
      constructor
      · rintro ⟨a,hak,ha⟩
        obtain ⟨p,hp,hap⟩ := (hr a).mp ha
        exact ⟨p,hp,a,hak,hap⟩
      · rintro ⟨p,hp,a,hak,hap⟩
        exact ⟨a,hak,(hr a).mpr ⟨p,hp,hap⟩⟩
    have rfn : Fn_d I ω A two r := by
      refine ⟨⟨⟨?_,?_⟩,?_⟩,finiteR⟩
      · intro a ha
        obtain ⟨p,hp,hap⟩ := (hr a).mp ha
        exact ((hP p).mp (fP p hp)).1.1.1 a hap
      · intro a k l hak hal
        obtain ⟨p,hp,hak⟩ := (parts a k).mp hak
        obtain ⟨q,hq,hal⟩ := (parts a l).mp hal
        exact agree p q i (fcode p hp) (fcode q hq) a k l hak hal
      · intro a k hak
        obtain ⟨p,hp,hak⟩ := (parts a k).mp hak
        exact ((hP p).mp (fP p hp)).1.2 a k hak
    have hrP := (hP r).mpr rfn
    obtainₛ W,hW := ⟪t∈P | Formula.satisfies_orderedPairMem_iff(t,r,R)⟫ using I
    -- Principal cones are regular by the separativity theorem.
    obtain ⟨W',hW',hro',hrW'⟩ := cone_exists Z order (coloring_separative Z hw hP hR hTwo ne) hrP
    have eq := Z.1.eq_of_same_members W W' (fun x => (hW x).trans (hW' x).symm)
    have hWLp : M.mem W Lp := eq.symm ▸ (hLp W').mpr ⟨(hL W').mpr hro',r,hrW',hrW'⟩
    refine ⟨W,hWLp,fun U hU => (hS.2 W U).mpr ⟨hWLp,hE U hU,?_⟩⟩
    have hroU := (hL U).mp ((hLp U).mp (hE U hU)).1
    obtain ⟨j',hj',hUj⟩ := hj.1.2.2 U hU
    obtain ⟨p,hp,hjp⟩ := hg.2.2 j' hj'
    obtain ⟨a,ha,hga⟩ := hjp
    obtain ⟨_,_,V,hjV,hpV,_⟩ := (relation j' p).mp ⟨a,ha,gsub a hga⟩
    have eqV := hv.1.2 j' V U hjV (back U j' hUj)
    have hpU := eqV ▸ hpV
    have psub : M.MemberSubset p r := fun t ht => (hr t).mpr ⟨p,(hF p).mpr ⟨j',a,ha,hga⟩,ht⟩
    have rle := (hR.2 r p).mpr ⟨hrP,hp,psub⟩
    intro t ht
    exact (ro_down Z order hroU).2 p hpU t ((hW t).mp ht).1
      (order.2.2.1 t r p ((hW t).mp ht).2 rle)

set_predicate LiftDense_d / liftdense_m (P R Lp E J) in M using Z,I :=
  ⟪∀ U, U∈J ↔ U∈Lp ∧ ∃ p∈E, ∀ q∈U, Formula.satisfies_orderedPairMem_iff(q,p,R)⟫

theorem completion_dense_family {ω P R L Lp S D : M.Domain} (hw : M.IsOmega ω)
    (order : PartialOrder_d Z P R) (sep : Separative_d Z P R)
    (hL : ∀ U, M.mem U L ↔ RO_d Z P R U) (hLp : Positive_d L Lp)
    (hS : InclusionOrder_d Z Lp S) (bD : M.CardinalLessOrEqual I D ω)
    (dense : ∀ E, M.mem E D → Dense_d Z P R E) :
    ∃ D', M.CardinalLessOrEqual I D' ω ∧ (∀ J, M.mem J D' → Dense_d Z Lp S J) ∧
      ∀ E, M.mem E D → ∃ J, M.mem J D' ∧ LiftDense_d Z P R Lp E J := by
  obtainₛ D',hD',f,hf,read := ⟪E∈D ↦ J | LiftDense_d(P,R,Lp,E,J)⟫ using I
  case total =>
    intro E hE
    obtainₛ J,hJ := ⟪U∈Lp | ∃ p∈E, ∀ q∈U, Formula.satisfies_orderedPairMem_iff(q,p,R)⟫ using I
    exact ⟨J,hJ⟩
  case unique =>
    intro E _ J K hJ hK
    exact Z.1.eq_of_same_members J K (fun U => (hJ U).trans (hK U).symm)
  have onto : M.IsSetSurjectiveOnto I f D D' := fun J hJ => by
    obtain ⟨E,hE,hJ⟩ := (hD' J).mp hJ
    exact ⟨E,hE,(read E J).mpr ⟨hE,hJ⟩⟩
  refine ⟨D',ZF.ordinal_image_bound_l I Z (hw.isOrdinal (ZF.modelsKP Z)) bD hf onto,?_,?_⟩
  · intro J hJ
    obtain ⟨E,hE,rel⟩ := (hD' J).mp hJ
    have de := dense E hE
    refine ⟨fun U hU => ((rel U).mp hU).1,fun U hU => ?_⟩
    obtain ⟨hUL,q,hq,_⟩ := (hLp U).mp hU
    have ro := (hL U).mp hUL
    obtain ⟨p,hp,hpq⟩ := de.2 q (ro.1 q hq)
    have hpP := de.1 p hp
    obtain ⟨V,hV,hroV,hpV⟩ := cone_exists Z order sep hpP
    have vpos := (hLp V).mpr ⟨(hL V).mpr hroV,p,hpV,hpV⟩
    have sub : M.MemberSubset V U := fun r hr =>
      (ro_down Z order ro).2 q hq r ((hV r).mp hr).1 (order.2.2.1 r p q ((hV r).mp hr).2 hpq)
    exact ⟨V,(rel V).mpr ⟨vpos,p,hp,fun r hr => ((hV r).mp hr).2⟩,(hS.2 V U).mpr ⟨vpos,hU,sub⟩⟩
  · intro E hE
    obtain ⟨J,hJ,heJ⟩ := hf.2.2 E hE
    exact ⟨J,hJ,((read E J).mp heJ).2⟩

set_predicate HitCone_d / hitcone_m (P R H p) in M using Z,I :=
  ⟪∃ U∈H, Cone_d(P,R,p,U)⟫

theorem completion_no_filter {ω A two zero one P R L Lp S D D' : M.Domain}
    (hsplit : NoSplit_d ω A) (hP : ∀ p, M.mem p P ↔ Fn_d I ω A two p)
    (order : PartialOrder_d Z P R) (hR : ReverseInclusion_d Z P R)
    (sep : Separative_d Z P R)
    (hL : ∀ U, M.mem U L ↔ RO_d Z P R U) (hLp : Positive_d L Lp)
    (hS : InclusionOrder_d Z Lp S) (hTwo0 : M.mem zero two) (hTwo1 : M.mem one two) (ne : zero≠one)
    (blocks : ∀ n, M.mem n ω → ∀ s, M.MemberSubset s n → ∀ k, M.mem k two →
      ∃ E, M.mem E D ∧ DenseBlock_d Z A P n s k E)
    (lift : ∀ E, M.mem E D → ∃ J, M.mem J D' ∧ LiftDense_d Z P R Lp E J) :
    ¬ ∃ H, Filter_d Z Lp S H ∧ ∀ J, M.mem J D' → ∃ U, M.mem U H ∧ M.mem U J := by
  rintro ⟨H,hH,meet⟩
  obtainₛ B,hB := ⟪a∈A | ∃ p∈P, Formula.satisfies_orderedPairMem_iff(a,one,p) ∧ HitCone_d(P,R,H,p)⟫ using I
  have hit n (hn : M.mem n ω) s (hs : M.MemberSubset s n) k (hk : M.mem k two) :
      ∃ p, M.mem p P ∧ HitCone_d Z P R H p ∧ ∃ a, M.mem a A ∧ Prefix_d a n s ∧ M.PairMember I a k p := by
    obtain ⟨E,hE,read⟩ := blocks n hn s hs k hk
    obtain ⟨J,hJ,rel⟩ := lift E hE
    obtain ⟨U,hUH,hUJ⟩ := meet J hJ
    obtain ⟨hU,p,hp,hbelow⟩ := (rel U).mp hUJ
    obtain ⟨hpP,a,ha,hpref,hak⟩ := (read p).mp hp
    obtain ⟨V,hV,hroV,hpV⟩ := cone_exists Z order sep hpP
    have vpos := (hLp V).mpr ⟨(hL V).mpr hroV,p,hpV,hpV⟩
    have UsubV : M.MemberSubset U V := fun q hq => (hV q).mpr
      ⟨((hL U).mp ((hLp U).mp hU).1).1 q hq,hbelow q hq⟩
    have hVH := hH.2.2.1 U hUH V vpos ((hS.2 U V).mpr ⟨hU,vpos,UsubV⟩)
    exact ⟨p,hpP,⟨V,hVH,hV⟩,a,ha,hpref,hak⟩
  apply hsplit B (fun a ha => ((hB a).mp ha).1)
  intro n hn s hs
  obtain ⟨p,hp,hpH,a,ha,hpref,hak⟩ := hit n hn s hs one hTwo1
  obtain ⟨q,hq,hqH,b,hb,hpref',hbk⟩ := hit n hn s hs zero hTwo0
  refine ⟨⟨a,(hB a).mpr ⟨ha,p,hp,hak,hpH⟩,hpref⟩,b,hb,?_,hpref'⟩
  intro hbB
  obtain ⟨_,r,hr,hbr,⟨V,hVH,hVr⟩⟩ := (hB b).mp hbB
  obtain ⟨U,hUH,hUq⟩ := hqH
  obtain ⟨W,hWH,hWU,hWV⟩ := hH.2.2.2 U hUH V hVH
  obtain ⟨_,t,ht,_⟩ := (hLp W).mp (hH.1 W hWH)
  have htq := ((hUq t).mp (((hS.2 W U).mp hWU).2.2 t ht)).2
  have htr := ((hVr t).mp (((hS.2 W V).mp hWV).2.2 t ht)).2
  have htP := ((hUq t).mp (((hS.2 W U).mp hWU).2.2 t ht)).1
  have qsub := ((hR.2 t q).mp htq).2.2
  have rsub := ((hR.2 t r).mp htr).2.2
  obtain ⟨d,hd,hdq⟩ := hbk
  obtain ⟨c,hc,hcr⟩ := hbr
  exact ne (((hP t).mp htP).1.1.2 b zero one ⟨d,hd,qsub d hdq⟩ ⟨c,hc,rsub c hcr⟩)

set_predicate CompleteBACounterexample_d / completebacounterexample_m (ω) in M using Z,I :=
  ⟪∃ L Lp e top S D, CompleteBoolean_d(L,e,top) ∧ Positive_d(L,Lp) ∧
    (∃ U∈Lp,U∈Lp) ∧ InclusionOrder_d(Lp,S) ∧ PartialOrder_d(Lp,S) ∧ CCC_d(ω,Lp,S) ∧
    (∃ code, CountableCentered_d(ω,Lp,S,code)) ∧ Formula.satisfies_cardinalLessOrEqual_iff(D,ω) ∧ (∀ J∈D,Dense_d(Lp,S,J)) ∧
    ¬ ∃ H, Filter_d(Lp,S,H) ∧ ∀ J∈D, ∃ U∈H,U∈J⟫

theorem irresolvable_reals_imply_not_MA_completeBA {ω A : M.Domain} (hw : M.IsOmega ω)
    (hA : InfiniteCylinders_d Z ω A) (hsplit : NoSplit_d ω A) :
    CompleteBACounterexample_d Z ω := by
  obtain ⟨zero,hzero,hz⟩ := hw.1.1
  obtain ⟨one,hone,ho⟩ := hw.1.2 zero hz
  have ne : zero≠one := fun e => hzero zero (e.symm ▸ hone.predecessor_mem)
  obtainₛ two,hTwo := ⟪{zero,one}⟫
  have fin : Finite_d I ω two := by
    obtainₛ singleton,hs := ⟪{zero}⟫
    have f := ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw hzero)
      (fun x => (hs x).trans (or_iff_right (hzero x)).symm)
    exact ZF.finite_insert_l I Z hw f (fun x => (hTwo x).trans (or_congr (hs x).symm Iff.rfl))
  obtain ⟨P,hP⟩ := ZF.fn_set_l I Z ω A two
  obtain ⟨R,hR,order⟩ := reverse_exists Z P
  have sep := coloring_separative Z hw hP hR hTwo ne
  obtain ⟨L,hL⟩ := ro_space Z P R
  obtainₛ Lp,hLp := ⟪U∈L | ∃ p∈U,p∈U⟫
  obtain ⟨S,hS,orderS⟩ := inclusion_exists Z Lp
  have BA := ro_complete_boolean Z order hL hzero
  have eP := (hP zero).mpr (ZF.fn_empty_l I Z hw hzero)
  have Ppos := hLp P |>.mpr ⟨(hL P).mpr (ro_top Z order),zero,eP,eP⟩
  obtain ⟨ccc,cent⟩ := completion_ccc Z hw hA.1 hP hR order hTwo ne hL hLp hS
  obtain ⟨D,bD,hd,blocks⟩ := countable_dense_blocks Z hw hA hP hR fin
  obtain ⟨D',bD',hd',lift⟩ := completion_dense_family Z hw order sep hL hLp hS bD hd
  exact ⟨L,Lp,zero,P,S,D',BA,hLp,⟨P,Ppos,Ppos⟩,hS,orderS,ccc,cent,bD',hd',
    completion_no_filter Z hsplit hP order hR sep hL hLp hS
      ((hTwo zero).mpr (Or.inl rfl)) ((hTwo one).mpr (Or.inr rfl)) ne blocks lift⟩

#print axioms ro_complete_boolean
#print axioms irresolvable_reals_imply_not_MA_completeBA
#print axioms completion_ccc
#print axioms completion_no_filter

end BasicCohenNative
