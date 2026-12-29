import KM7CountableFusion
import KM7AmorphousExactSupplement

/-! Countable-support actual common floor, adapted and credited from the verified finite floor construction. -/
set_option autoImplicit false
namespace K7
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal Karagila7.Native KY.Guarded
universe u
variable {M : Structure.{u}} {P Q : GenericPresentation M}
variable {K X L J E r C A R f H ω : M.Domain} {Z : M.Models ZF}

abbrev KaplanCountableBasis (P : GenericPresentation M) (Z : M.Models ZF) (H ω J : M.Domain) :=
  KY.Guarded.Basis kaplanCountableGuard P.asKY H (KaplanCountableSupport Z ω J)

noncomputable abbrev countableSymmetric (P : GenericPresentation M) (Z : M.Models ZF)
    (basis : KaplanCountableBasis P Z H ω J) := model (basis.pool Z) P.G

namespace Native.Projection
variable (F : Projection Z P X L J E r C A R f)
variable (tag : KapGuardTag_d (M := M) P.z P.B X L J H ω)
variable (basis : KaplanCountableBasis P Z H ω J)
variable (fin : K7.Countable.Small Z ω E)
variable (π : InverseProjection P (F.strict.projected Z) K)
variable (rev : ∀ s p, Entry_d M s p K ↔ Entry_d M p s f)
include tag fin π rev basis

theorem countableHsLift {x t : M.Domain} (xt : Nmap_d M K x t) :
    Allowed (hsGuard kaplanCountableGuard) P.asKY t := by
  obtain ⟨T,ht,supp,all⟩ := π.hereditary Z xt
  obtain ⟨d⟩ := basis.inhabited
  let guard : KaplanCountableSupport Z ω J := ⟨E,d.coords,fin,d.small⟩
  refine (hsRead Z).mpr ⟨T,ht,?_⟩
  intro s hs
  obtain ⟨a,as'⟩ := all s hs
  refine ⟨(kaplanCountableGuard_read Z P.asKY tag (π.isName Z as')).mpr ⟨guard,?_⟩,
    fun y p edge => (supp_entry_l M supp hs edge).1⟩
  intro U hU level
  obtain ⟨B,perm,_,act,fix⟩ := level
  exact π.fixed Z (basis.act U hU) (fun p q pq b =>
    (rev b p).trans ((F.invariant perm fix act pq b).trans (rev b q).symm)) as'

theorem countableHsFloor :
    ∃ e : F.quotient.Domain → (countableSymmetric P Z basis).Domain,
      Function.Injective e ∧
      (∀ x y, (countableSymmetric P Z basis).mem y (e x) ↔ ∃ z, F.quotient.mem z x ∧ e z = y) ∧
      ∀ x, (e x).val = π.embed Z x := by
  have contained (x : F.quotient.Domain) :
      ∃ t, Allowed (hsGuard kaplanCountableGuard) P.asKY t ∧ P.Value t (π.embed Z x) := by
    obtain ⟨a,_,ax⟩ := value_name_l x
    obtain ⟨t,at'⟩ := nmap_exists_l M Z K a
    exact ⟨t,F.countableHsLift tag basis fin π rev at',π.read Z ax at'⟩
  let e : F.quotient.Domain → (countableSymmetric P Z basis).Domain :=
    fun x => ⟨π.embed Z x,contained x⟩
  refine ⟨e,fun x y h => π.inj Z (congrArg Subtype.val h),?_,fun _ => rfl⟩
  intro x y
  refine (π.full Z x y.val).trans ?_
  refine exists_congr (fun z => and_congr_right (fun _ => ?_))
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

omit π rev in
theorem countableZfcFloorInsideHS (h : M.Models ZFC) :
    F.quotient.Models ZFC ∧ (countableSymmetric P Z basis).Models ZF ∧
    ∃ e : F.quotient.Domain → (countableSymmetric P Z basis).Domain,
      Function.Injective e ∧
      ∀ x y, (countableSymmetric P Z basis).mem y (e x) ↔ ∃ z, F.quotient.mem z x ∧ e z = y := by
  obtain ⟨_,rev,π⟩ := F.inverseGraph
  obtain ⟨e,inj,full,_⟩ := F.countableHsFloor tag basis fin π rev
  exact ⟨F.zfc h,basis.zf Z P.gen,e,inj,full⟩

#print axioms countableHsLift
#print axioms countableHsFloor
#print axioms countableZfcFloorInsideHS
end Native.Projection
end K7


namespace K7.Native.Projection
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal Karagila7.Native KY.Guarded LargeCardinal
universe u
variable {M : Structure.{u}} {P : GenericPresentation M} {X L J E r C A R f H ω D : M.Domain}
variable {Z : M.Models ZF}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem countableActualTraceRich (F : Projection Z P X L J E r C A R f)
    (tag : KapGuardTag_d (M := M) P.z P.B X L J H ω)
    (basis : KaplanCountableBasis P Z H ω J)
    (fin : K7.Countable.Small Z ω E)
    (hH : ∀ U, M.mem U H ↔ GroupGraphCode_d (M := M) X L J P.B U)
    (hD : M.mem D J) (dx : M.MemberSubset D X)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J) :
    ∃ K, ∃ π : InverseProjection P (F.strict.projected Z) K,
      ∃ e : F.quotient.Domain → (countableSymmetric P Z basis).Domain,
      (∀ s p, Entry_d M s p K ↔ Entry_d M p s f) ∧
      (∀ x, (e x).val = π.embed Z x) ∧ Function.Injective e ∧
      (∀ x y, (countableSymmetric P Z basis).mem y (e x) ↔ ∃ z, F.quotient.mem z x ∧ e z = y) ∧
      ∀ (U : (countableSymmetric P Z basis).Domain) (b : M.Domain),
        P.Value b U.val →
        (∀ V, M.mem V H → CoordSupportLevel (M := M) X L J P.B E D V → Nmap_d M V b b) →
        ∀ w : F.quotient.Domain, (∀ x, (countableSymmetric P Z basis).mem (e x) U → F.quotient.mem x w) →
        ∃ T : F.quotient.Domain, ∀ x, F.quotient.mem x T ↔ (countableSymmetric P Z basis).mem (e x) U := by
  obtain ⟨J₀,jπ,jstab⟩ := F.localRepair Z hH basis.act hD dx unionSmall
  obtain ⟨K,rev,π⟩ := F.inverseGraph
  obtain ⟨e,inj,full,eVal⟩ := F.countableHsFloor tag basis fin π rev
  let charts : J₀.Charts e := {
    outer := Subtype.val
    outerMem := fun _ _ => Iff.rfl
    inner := id
    innerMem := fun _ _ => Iff.rfl
    onto := fun x => ⟨x,rfl⟩
    lifts := by
      intro T supp
      obtainₛ S,hS,L,lf,graph := ⟪a ∈ T ↦ h | Nmap_d(K,a,h)⟫ using I
      case total => exact fun a _ => nmap_exists_l M Z K a
      case unique => exact fun a _ h h' hh hh' => nmap_unique_l M Z.1 (check_ind_l M Z) K a h h' hh hh'
      refine ⟨L,fun a ha => (lf.2.2 a ha).elim fun h hh => ⟨h,hh.2⟩,?_⟩
      intro a h ha ah
      have map := ((graph a h).mp ah).2
      refine ⟨?_,?_⟩
      · intro V st au
        obtain ⟨hv,B,perm,_,act,fix⟩ := (jstab V).mp st
        exact π.fixed Z au (fun p q pq b => (rev b p).trans ((F.invariant perm fix act pq b).trans (rev b q).symm)) map
      · intro x val
        change P.Value h (e x).val
        rw [eVal x]
        exact π.read Z val map }
  refine ⟨K,π,e,rev,eVal,inj,full,?_⟩
  intro U b val fix w bound
  exact J₀.boundedTrace Z charts val (fun V st _ => let hh := (jstab V).mp st; fix V hh.1 hh.2) w bound

#print axioms countableActualTraceRich
end K7.Native.Projection



namespace K7.Native.Projection
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal Karagila7.Native KY.Guarded LargeCardinal
universe u
variable {M : Structure.{u}} {P : GenericPresentation M} {X L J E r C A R f H ω D b κ U k u : M.Domain}
variable {Z : M.Models ZF}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem countableConcreteFloorWithKaplan (F : Projection Z P X L J E r C A R f)
    (tag : KapGuardTag_d (M := M) P.z P.B X L J H ω)
    (basis : KaplanCountableBasis P Z H ω J)
    (fin : K7.Countable.Small Z ω E)
    (hH : ∀ V, M.mem V H ↔ GroupGraphCode_d (M := M) X L J P.B V)
    (hD : M.mem D J) (dx : M.MemberSubset D X)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (hb : P.G b) (empty : ∀ x, ¬ M.mem x b)
    (ck : Check_d M b κ k) (cu : Check_d M b U u) (coordinates : M.MemberSubset X κ)
    {vκ vU : (countableSymmetric P Z basis).Domain} (vk : P.Value k vκ.val) (vu : P.Value u vU.val)
    (SCell : {i : M.Domain // M.mem i L} → (countableSymmetric P Z basis).Domain)
    (cells : ∀ i, ∃ C₁ t₁, CheckedConditionName (M := M) P.B b X C₁ t₁ ∧
      (∀ x p, Entry_d M x p C₁ ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i.val p) ∧ P.Value t₁ (SCell i).val)
    (classify : FloorClassification F b k u) :
    ∃ T : K7.Floor vκ SCell, T.Kaplan ∧ T.e T.ground = vU ∧ (∀ i, T.named i ↔ M.mem i.val E) ∧
      ∀ (V : (countableSymmetric P Z basis).Domain) (t : M.Domain), P.Value t V.val →
        (∀ a, M.mem a H → CoordSupportLevel (M := M) X L J P.B E D a → Nmap_d M a t t) →
        ((countableSymmetric P Z basis).MemberSubset V vκ → ∃ x, T.e x = V) ∧
        (Nm_measure_d (M := countableSymmetric P Z basis) vκ V → T.HasTrace V) := by
  classical
  let W := countableSymmetric P Z basis
  let Q := F.strict.projected Z
  have WZ := basis.zf Z P.gen
  have NZ := F.zf
  obtain ⟨K,π,e,rev,eVal,inj,full,capture⟩ := F.countableActualTraceRich tag basis fin hH hD dx unionSmall
  obtain ⟨kk,kkv,ek⟩ := F.groundInFloor hb empty π rev ck vk
  obtain ⟨uu,uuv,eu⟩ := F.groundInFloor hb empty π rev cu vu
  have kkEq : e kk = vκ := Subtype.ext ((eVal kk).trans ek)
  have uuEq : e uu = vU := Subtype.ext ((eVal uu).trans eu)
  obtain ⟨qb,top⟩ := F.emptyTop hb empty rev
  have qb' := (Q.gen.proper b qb).1
  obtain ⟨l,lv,lf,li⟩ := check_map_l Q.ord Z Q.gen qb
  have lκ : l κ = kk := qval_unique_l (lv κ k ck) kkv
  obtain ⟨Cs,ts,ns,rs⟩ := nativeCell_exists Z X A r qb'
  obtain ⟨star,starv⟩ := name_value_l (R := R) (z := A) (U := Q.G) ns.name
  have sb : F.quotient.MemberSubset star kk := by
    intro x hx
    obtain ⟨d,dx,ex,_,_,_⟩ := (checkedConditionName_value Z Q.ord Q.gen qb' ns l lv starv x).mp hx
    exact lκ ▸ (lf κ x).mpr ⟨d,coordinates d dx,ex⟩
  let Labels := {i : M.Domain // M.mem i L}
  have find (i : Labels) (hi : M.mem i.val E) : ∃ (C₂ t₂ : M.Domain) (y : F.quotient.Domain),
      CheckedConditionName (M := M) A b X C₂ t₂ ∧
      (∀ x p, Entry_d M x p C₂ ↔ M.mem x X ∧ M.mem p A ∧ Entry_d M x i.val p) ∧
      Q.Value t₂ y ∧ e y = SCell i := by
    obtain ⟨C₁,t₁,c,rd,v⟩ := cells i
    obtain ⟨C₂,t₂,y,c₂,rd₂,vy,ey⟩ := F.namedCellImage hb empty π rev hi c rd v
    exact ⟨C₂,t₂,y,c₂,rd₂,vy,Subtype.ext ((eVal y).trans ey)⟩
  let c (i : Labels) (hi : M.mem i.val E) := Classical.choose (find i hi)
  let t (i : Labels) (hi : M.mem i.val E) := Classical.choose (Classical.choose_spec (find i hi))
  let y (i : Labels) (hi : M.mem i.val E) := Classical.choose (Classical.choose_spec (Classical.choose_spec (find i hi)))
  have cert (i : Labels) (hi : M.mem i.val E) : CheckedConditionName (M := M) A b X (c i hi) (t i hi) ∧
      (∀ x p, Entry_d M x p (c i hi) ↔ M.mem x X ∧ M.mem p A ∧ Entry_d M x i.val p) ∧
      Q.Value (t i hi) (y i hi) ∧ e (y i hi) = SCell i :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (find i hi)))
  let cs (i : Labels) : F.quotient.Domain := if hi : M.mem i.val E then y i hi else kk
  have cellEq i (hi : M.mem i.val E) : e (cs i) = SCell i := by
    simp only [cs,dite_eq_left hi]
    exact (cert i hi).2.2.2
  have out i (hi : M.mem i.val E) x (hx : F.quotient.mem x star) : ¬ F.quotient.mem x (cs i) := by
    simp only [cs,dite_eq_left hi]
    exact kaplanCell_values_disjoint Z Q.asKY Q.gen F.pool F.rel (i := r) (j := i.val) qb
      (fun eq => F.cut.outside (eq.symm ▸ hi)) ns (cert i hi).1 rs (cert i hi).2.1 starv (cert i hi).2.2.1 x hx
  let T : K7.Floor vκ SCell := ⟨F.quotient,NZ,e,inj,full,kk,kkEq,
    fun i => M.mem i.val E,cs,cellEq,star,sb,out,uu⟩
  have sameVal {i C₁ t₁ C₂ t₂ : M.Domain} {a₁ a₂ : F.quotient.Domain}
      (c₁ : CheckedConditionName (M := M) A b X C₁ t₁) (c₂ : CheckedConditionName (M := M) A b X C₂ t₂)
      (r₁ : ∀ x p, Entry_d M x p C₁ ↔ M.mem x X ∧ M.mem p A ∧ Entry_d M x i p)
      (r₂ : ∀ x p, Entry_d M x p C₂ ↔ M.mem x X ∧ M.mem p A ∧ Entry_d M x i p)
      (v₁ : Q.Value t₁ a₁) (v₂ : Q.Value t₂ a₂) : a₁ = a₂ := by
    apply NZ.1.eq_of_same_members
    intro x
    refine ((checkedConditionName_value Z Q.ord Q.gen qb' c₁ l lv v₁ x).trans ?_).trans
      (checkedConditionName_value Z Q.ord Q.gen qb' c₂ l lv v₂ x).symm
    exact exists_congr (fun d => and_congr_right (fun _ => and_congr_right (fun _ =>
      exists_congr (fun p => and_congr_right (fun _ => (r₁ d p).trans (r₂ d p).symm)))))
  have kap : T.Kaplan := by
    intro ν nν
    obtain ⟨i,C₀,t₀,Y,hi,c₀,rd₀,v₀,g₀⟩ := classify kk uu kkv uuv ν nν
    rcases (F.cut.cut i).mp hi with hE|eq
    · let j : Labels := ⟨i,F.cut.named i hE⟩
      have same := sameVal c₀ (cert j hE).1 rd₀ (cert j hE).2.1 v₀ (cert j hE).2.2.1
      have hj : M.mem j.val E := hE
      have ecell : cs j = y j hj := by simp only [cs,dite_eq_left hj]
      refine .inr ⟨j,hj,?_⟩
      change K7.Generated kk uu (cs j) ν
      rw [ecell,← same]
      exact g₀
    · subst i
      apply Or.inl
      change K7.Generated kk uu star ν
      rw [← sameVal c₀ ns rd₀ rs v₀ starv]
      exact g₀
  refine ⟨T,kap,uuEq,fun _ => Iff.rfl,?_⟩
  intro V t₀ vv fix
  have mem {a x : F.quotient.Domain} : F.quotient.mem x a ↔ W.mem (e x) (e a) := (KP.kp_mem_image_l e inj full).symm
  constructor
  · intro sub
    obtain ⟨s,tr⟩ := capture V t₀ vv fix kk (fun x hx => mem.mpr (kkEq.symm ▸ sub _ hx))
    refine ⟨s,WZ.1.eq_of_same_members (e s) V ?_⟩
    intro y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := (full s y).mp hy
      exact (tr x).mp hx
    · intro hy
      obtain ⟨x,hx,rfl⟩ := (full kk y).mp (kkEq.symm ▸ sub y hy)
      exact (full s (e x)).mpr ⟨x,(tr x).mpr hy,rfl⟩
  · intro nu
    obtain ⟨pow,powRead⟩ := ZF.exists_powerSet NZ kk
    exact capture V t₀ vv fix pow (fun x xu => (powRead x).mpr (fun a ha =>
      mem.mpr (kkEq.symm ▸ nu.ultra.1.1 (e x) xu _ (mem.mp ha))))

#print axioms countableConcreteFloorWithKaplan
end K7.Native.Projection




namespace K7.Native
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal Karagila7.Native KY.Guarded LargeCardinal
universe u
variable {M : Structure.{u}} {P : GenericPresentation M}
variable {X L J H ω b κ U k u : M.Domain} {Z : M.Models ZF}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable (src : Source Z P X L J)
variable (tag : KapGuardTag_d (M := M) P.z P.B X L J H ω)
variable (basis : KaplanCountableBasis P Z H ω J)
variable (level : ∀ d F, basis.level d F ↔ CoordSupportLevel (M := M) X L J P.B d.labels d.coords F)
variable (hH : ∀ V, M.mem V H ↔ GroupGraphCode_d (M := M) X L J P.B V)
variable (idealSub : ∀ D, M.mem D J → M.MemberSubset D X)
variable (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
variable (hb : P.G b) (empty : ∀ x, ¬ M.mem x b) (hw : M.IsOmega ω)
variable (ck : Check_d M b κ k) (cu : Check_d M b U u) (coordinates : M.MemberSubset X κ)
local_alias "W" => countableSymmetric P Z basis
variable {vκ vU B : W.Domain} (vk : P.Value k vκ.val) (vu : P.Value u vU.val)
variable {SCell ACell : {i : M.Domain // M.mem i L} → W.Domain}
variable (orbit : K7.CellOrbit vκ B SCell ACell)
variable (cells : ∀ i, ∃ C₁ t₁, CheckedConditionName (M := M) P.B b X C₁ t₁ ∧
      (∀ x p, Entry_d M x p C₁ ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i.val p) ∧ P.Value t₁ (SCell i).val)
variable (classify : ∀ E r C A R f, ∀ F : Projection Z P X L J E r C A R f,
      K7.Countable.Small Z ω E → F.FloorClassification b k u)
variable (large : ¬ K7.Countable.Small Z ω L)
include large src tag level hH idealSub unionSmall hb empty ck cu coordinates vk vu orbit cells classify

/-- Comparison in one actual common floor, using a shared support for the
three names. No preexisting Tower.Covers or Tower.Captures is assumed. -/
theorem countableDeterminedByKaplan {μ ν : W.Domain} (nμ : Nm_measure_d vκ μ) (nν : Nm_measure_d vκ ν)
    (same : ∀ i, W.mem (SCell i) μ ↔ W.mem (SCell i) ν) : μ = ν := by
  classical
  have WZ := basis.zf Z P.gen
  apply WZ.1.eq_of_same_members
  intro Y
  by_cases sub : W.MemberSubset Y vκ
  · obtain ⟨a,va⟩ := representative (basis.pool Z) μ
    obtain ⟨c,vc⟩ := representative (basis.pool Z) ν
    obtain ⟨y,vy⟩ := representative (basis.pool Z) Y
    obtain ⟨dμ,hμ⟩ := (basis.read a va.1.1).mp (hsRoot Z va.1)
    obtain ⟨dν,hν⟩ := (basis.read c vc.1.1).mp (hsRoot Z vc.1)
    obtain ⟨dY,hY⟩ := (basis.read y vy.1.1).mp (hsRoot Z vy.1)
    obtain ⟨d',ref'⟩ := basis.refines dμ dν
    obtain ⟨d,refineAll⟩ := basis.refines d' dY
    obtainₛ E,hE := ⟪i ∈ d.labels | i ∈ L⟫
    have fin : K7.Countable.Small Z ω E := K7.Countable.smallSubset Z d.countable (fun i hi => ((hE i).mp hi).1)
    have outside : ∃ r, M.mem r L ∧ ¬ M.mem r E := Classical.byContradiction (fun h =>
      large (K7.Countable.smallSubset Z fin (fun i hi => Classical.byContradiction (fun he => h ⟨i,hi,he⟩))))
    obtain ⟨r,hr,out⟩ := outside
    obtain ⟨C,A,R,f,F⟩ := projectGround Z src (fun i hi => ((hE i).mp hi).2) hr out
    have refineLevel V (hV : CoordSupportLevel (M := M) X L J P.B E d.coords V) : basis.level d V := by
      obtain ⟨Q,perm,ev,act,fix⟩ := hV
      exact (level d V).mpr ⟨Q,perm,ev,act,fix.1,fun x i j hx hi ij =>
        fix.2 x i j hx ((hE i).mpr ⟨hi,(perm.bounds x i j ij).2.1⟩) ij⟩
    obtain ⟨T,kap,_,_,capture⟩ := F.countableConcreteFloorWithKaplan tag basis fin hH d.small (idealSub _ d.small) unionSmall
      hb empty ck cu coordinates vk vu SCell cells (classify E r C A R f F fin)
    have fixμ V (hV : M.mem V H) (st : CoordSupportLevel (M := M) X L J P.B E d.coords V) :=
      hμ V hV (ref' V hV ((refineAll V hV (refineLevel V st)).1)).1
    have fixν V (hV : M.mem V H) (st : CoordSupportLevel (M := M) X L J P.B E d.coords V) :=
      hν V hV (ref' V hV ((refineAll V hV (refineLevel V st)).1)).2
    have fixY V (hV : M.mem V H) (st : CoordSupportLevel (M := M) X L J P.B E d.coords V) :=
      hY V hV (refineAll V hV (refineLevel V st)).2
    obtain ⟨Y',rfl⟩ := (capture Y y vy.2 fixY).1 sub
    exact T.compare WZ kap orbit.bounds orbit.disjoint nμ nν same
      ((capture μ a va.2 fixμ).2 nμ) ((capture ν c vc.2 fixν).2 nν) Y'
  · exact iff_of_false (fun h => sub (nμ.ultra.1.1 Y h)) (fun h => sub (nν.ultra.1.1 Y h))


#print axioms countableDeterminedByKaplan
end K7.Native

namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Model.Forcing.Internal LargeCardinal InnerModel KY.Guarded
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z
variable {X L J H ω : M.Domain}
theorem kaplanCountableHS_cellOrbit_of_split (P : KY.Order M)
    (basis : KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    (tag : KapGuardTag_d (M := M) P.z P.B X L J H ω)
    (level : ∀ d F, basis.level d F ↔
      CoordSupportLevel (M := M) X L J P.B d.labels d.coords F)
    (hH : ∀ F, M.mem F H ↔ GroupGraphCode_d (M := M) X L J P.B F)
    (kap : ∀ p, M.mem p P.B ↔ KapCondition_d I X L J p)
    (rel : ∀ p q, Entry_d M p q P.R ↔ M.mem p P.B ∧ M.mem q P.B ∧ M.MemberSubset q p)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (properSmall : ∀ K, M.mem K J → ∃ x, M.mem x X ∧ ¬ M.mem x K)
    (enumerate : Nat → M.Domain) (surj : Function.Surjective enumerate)
    {G : M.Domain → Prop} (gen : Generic_d M P.B P.R P.z G)
    (fullZF : (extension_l M Z P.B P.R P.z G).Models ZF)
    {b D W T U u k e : M.Domain} (pool : KaplanCountableNicePool (M := M) P b D W T)
    (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (top : ∀ p, M.mem p P.B → Entry_d M p b P.R)
    (hb : G b) (hU : Check_d M b U u) (hK : Check_d M b D k)
    (checkHS : ∀ d s, Check_d M b d s → Allowed (hsGuard kaplanCountableGuard) P s)
    (hw : M.IsOmega ω) (eJ : M.mem e J) (empty : ∀ x, ¬ M.mem x e)
    (large : ¬ K7.Countable.Small Z ω L)
    (dis : Distributive_d (M := M) P.B P.R P.z ω)
    (closure : ∀ w : (model (basis.pool Z) G).Domain, (model (basis.pool Z) G).IsOmega w →
      ∀ X : (model (basis.pool Z) G).Domain, ∀ f : (extension_l M Z P.B P.R P.z G).Domain,
      (extension_l M Z P.B P.R P.z G).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (preserves_zf_l P.laws Z gen))) f w.val X.val →
      ∃ v : (model (basis.pool Z) G).Domain, v.val = f)
    (coordinates : M.MemberSubset X D) (unonempty : ∃ V, M.mem V U)
    (shrink : ∀ K, M.mem K J → ∀ Y, M.mem Y U → ∃ Y', M.mem Y' U ∧
      ∀ x, M.mem x Y' → M.mem x Y ∧ ¬ M.mem x K)
    {κ U₀ : (model (basis.pool Z) G).Domain}
    (vk : value (basis.pool Z) k κ) (vu : value (basis.pool Z) u U₀)
    (ambient : ∀ i, M.mem i L → ∀ C S s,
      CheckedConditionName (M := M) P.B b X C S →
      (∀ x p, Entry_d M x p C ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i p) →
      Qval_d M P.B P.R P.z G S s →
      SplitMeasure (N := extension_l M Z P.B P.R P.z G) κ.val U₀.val s) :
    ∃ A w : (model (basis.pool Z) G).Domain,
      (model (basis.pool Z) G).IsOmega w ∧
      K7.Countable.Amorphous (basis.zf Z gen) w A ∧
      ∃ (SCell ACell : {i : M.Domain // M.mem i L} → (model (basis.pool Z) G).Domain),
        K7.CellOrbit κ A SCell ACell ∧ ∀ i, ∃ C a,
          CheckedConditionName (M := M) P.B b X C a ∧
          (∀ x p, Entry_d M x p C ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i.val p) ∧
          value (basis.pool Z) a (SCell i) := by
  let Wmod := model (basis.pool Z) G
  let Ex := extension_l M Z P.B P.R P.z G
  have hb' := gen.proper b hb
  obtain ⟨S,f,N,t,hf,rf,rS,cells,orbit,tn,ht⟩ :=
    kaplanCountableHS_labelFamily Z P basis tag pool rel top fixB hb'.1 hb'.2 hU hw eJ empty
  have total i (hi : M.mem i L) : ∃ v, Entry_d M i v f :=
    (hf.2.2 i hi).elim fun v h => ⟨v,h.2⟩
  have single i t μ (hi : M.mem i L) (hit : Entry_d M i t f)
      (hμ : value (basis.pool Z) t μ) :
      ∃ C a, ∃ s : Wmod.Domain, ∃ Ufull : Ex.Domain,
        CheckedConditionName (M := M) P.B b X C a ∧
        (∀ x p, Entry_d M x p C ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i p) ∧
        value (basis.pool Z) a s ∧ Nm_measure_d (M := Ex) κ.val Ufull ∧
        Ex.mem s.val Ufull ∧ (∀ y : Wmod.Domain, Wmod.mem y μ ↔ Ex.mem y.val Ufull) ∧
        Nm_measure_d (M := Wmod) κ μ := by
    obtain ⟨C,a,ac,rd,ha,ng,_⟩ := cells i t hit
    obtain ⟨s,hs⟩ := valExists (G := G) (basis.pool Z) ha
    obtain ⟨Ufull,nu,df⟩ := ambient i hi C a s.val ac rd hs.2
    have nμ := kaplanCountableHS_generator_normal Z P basis gen fullZF pool hb fixB checkHS hK ng vk vu hs hμ Ufull nu df
    have trace y : Wmod.mem y μ ↔ Ex.mem y.val Ufull := by
      rw [df]
      exact (kaplanCountableGenerator_internal_membership Z P basis gen pool hb fixB checkHS hK ng vk vu hs hμ y).trans
        (and_congr ⟨fun h x hx => by
            obtain ⟨w,he⟩ := transitive (basis.pool Z) Z gen y hx
            exact he ▸ h w (by change w.val ∈ y.val; rw [he]; exact hx),
          fun h x hx => h x.val hx⟩
          (kaplanCountableFoundedBy_transitive Z basis gen U₀ s y).symm)
    obtain ⟨g,hg,hgmem,_⟩ := check_map_l P.laws Z gen hb
    have kEq : g D = κ.val := qval_unique_l (hg D k hK) vk.2
    have uEq : g U = U₀.val := qval_unique_l (hg U u hU) vu.2
    have contain : Ex.MemberSubset s.val κ.val := by
      intro y hy
      obtain ⟨d,hd,rfl,_,_,_⟩ := (checkedConditionName_value Z P.laws gen hb'.1 ac g hg hs.2 y).mp hy
      exact kEq ▸ (hgmem D (g d)).mpr ⟨d,coordinates d hd,rfl⟩
    obtain ⟨V,hV⟩ := unonempty
    have hVg : Ex.mem (g V) U₀.val := uEq ▸ (hgmem U (g V)).mpr ⟨V,hV,rfl⟩
    have accepts := (df s.val).mpr ⟨contain,g V,hVg,fun _ _ h => h⟩
    exact ⟨C,a,s,Ufull,ac,rd,hs,nu,accepts,trace,nμ⟩
  have normal i v μ (hi : M.mem i L) (hit : Entry_d M i v f) (val : value (basis.pool Z) v μ) :
      Nm_measure_d (M := Wmod) κ μ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := single i v μ hi hit val
    exact h
  have dist i j v w (μ ν : Wmod.Domain) (hi : M.mem i L) (hj : M.mem j L) (ne : i ≠ j)
      (hiv : Entry_d M i v f) (hjw : Entry_d M j w f)
      (vμ : value (basis.pool Z) v μ) (vν : value (basis.pool Z) w ν) : μ ≠ ν := by
    obtain ⟨Ci,a,si,Ui,ci,ri,vsi,_,ai,tri,_⟩ := single i v μ hi hiv vμ
    obtain ⟨Cj,c,sj,Uj,cj,rj,vsj,nj,aj,trj,_⟩ := single j w ν hj hjw vν
    exact kaplanCountableGenerator_distinct Z P basis gen kap rel hb ne ci cj ri rj vsi vsj nj ai aj tri trj
  have on v (hv : M.mem v S) : ∃ i, Entry_d M i v f := by
    obtain ⟨i,hi,h⟩ := (rS v).mp hv
    exact ⟨i,(rf i v).mpr ⟨hi,h⟩⟩
  obtain ⟨A,_,cover,w,ww,am⟩ := kaplanCountableHS_amorphousOrbit Z P basis level hH kap rel unionSmall properSmall
    enumerate surj gen pool fixB top hU hw shrink hf large dis closure on cells orbit tn ht dist
  classical
  let Labels := {i : M.Domain // M.mem i L}
  have chooseWitness (i : Labels) : ∃ (v C a : M.Domain) (μ s : Wmod.Domain),
      Entry_d M i.val v f ∧ value (basis.pool Z) v μ ∧
      CheckedConditionName (M := M) P.B b X C a ∧
      (∀ x p, Entry_d M x p C ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i.val p) ∧
      value (basis.pool Z) a s ∧ Wmod.mem s μ ∧ Nm_measure_d (M := Wmod) κ μ := by
    obtain ⟨v,iv⟩ := total i.val i.property
    obtain ⟨_,_,_,_,_,_,av⟩ := cells i.val v iv
    obtain ⟨μ,vμ⟩ := valExists (G := G) (basis.pool Z) av
    obtain ⟨C,a,s,Ufull,ac,rd,hs,nu,acc,tr,nμ⟩ := single i.val v μ i.property iv vμ
    exact ⟨v,C,a,μ,s,iv,vμ,ac,rd,hs,(tr s).mpr acc,nμ⟩
  let v (i : Labels) := Classical.choose (chooseWitness i)
  let C (i : Labels) := Classical.choose (Classical.choose_spec (chooseWitness i))
  let a (i : Labels) := Classical.choose (Classical.choose_spec (Classical.choose_spec (chooseWitness i)))
  let μ (i : Labels) := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (chooseWitness i))))
  let s (i : Labels) := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (chooseWitness i)))))
  have wtn (i : Labels) : Entry_d M i.val (v i) f ∧ value (basis.pool Z) (v i) (μ i) ∧
      CheckedConditionName (M := M) P.B b X (C i) (a i) ∧
      (∀ x p, Entry_d M x p (C i) ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i.val p) ∧
      value (basis.pool Z) (a i) (s i) ∧ Wmod.mem (s i) (μ i) ∧ Nm_measure_d (M := Wmod) κ (μ i) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (chooseWitness i)))))
  refine ⟨A,w,ww,am,s,μ,?_,fun i => ⟨C i,a i,(wtn i).2.2.1,(wtn i).2.2.2.1,(wtn i).2.2.2.2.1⟩⟩
  refine ⟨?_,fun i => (wtn i).2.2.2.2.2.2,fun i => (wtn i).2.2.2.2.2.1,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨i,v',iv,vx⟩ := (cover x).mp hx
      let j : Labels := ⟨i,hf.input_mem_of_pairMember iv⟩
      have ev := hf.1.2 i (v j) v' (wtn j).1 iv
      have eq := qval_unique_l (ev ▸ (wtn j).2.1.2) vx
      exact ⟨j,Subtype.ext eq⟩
    · rintro ⟨i,rfl⟩
      exact (cover (μ i)).mpr ⟨i.val,v i,(wtn i).1,(wtn i).2.1.2⟩
  · intro i j ne x xi xj
    exact kaplanCell_values_disjoint Z P gen kap rel hb (fun h => ne (Subtype.ext h))
      (wtn i).2.2.1 (wtn j).2.2.1 (wtn i).2.2.2.1 (wtn j).2.2.2.1
      (wtn i).2.2.2.2.1.2 (wtn j).2.2.2.2.1.2 x.val xi xj


#print axioms kaplanCountableHS_cellOrbit_of_split
end Karagila7.Native

namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal LargeCardinal
open KY.Guarded Karagila7.Native
universe u
variable {M : Structure.{u}}
def PreparedCountableFloorClassification (ZC : M.Models ZFC) (X L J ω κ U : M.Domain) : Prop :=
  let Z := ZFC.models_zf_l ZC
  ∀ (P : K7.GenericPresentation M), K7.Native.Source Z P X L J → ∀ b k u,
    P.G b → (∀ x, ¬ M.mem x b) → Check_d M b κ k → Check_d M b U u →
    ∀ E r C A R f, ∀ F : K7.Native.Projection Z P X L J E r C A R f,
      K7.Countable.Small Z ω E → F.FloorClassification b k u


theorem allCountableAmorphous_from_Kaplan (ZC : M.Models ZFC)
    (enumerate : Nat → M.Domain) (surj : Function.Surjective enumerate)
    {X L J ω κ U emptyD : M.Domain}
    (hw : M.IsOmega ω) (ok : M.IsOrdinal κ) (hwκ : M.mem ω κ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (localReg : ∀ γ, M.mem γ X → M.mem ω γ ∧ M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) γ)
    (hJ : ∀ D, M.mem D J ↔ KaplanSmall_d κ X D)
    (large : ¬ K7.Countable.Small (ZFC.models_zf_l ZC) ω L)
    (coordinates : M.MemberSubset X κ) (uNonempty : ∃ V, M.mem V U)
    (eSmall : M.mem emptyD J) (empty : ∀ x, ¬ M.mem x emptyD)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (properSmall : ∀ K, M.mem K J → ∃ x, M.mem x X ∧ ¬ M.mem x K)
    (shrink : ∀ K, M.mem K J → ∀ Y, M.mem Y U → ∃ Y', M.mem Y' U ∧
      ∀ x, M.mem x Y' → M.mem x Y ∧ ¬ M.mem x K)
    (ambient : KaplanAmbientSplitLaw ZC X J L κ U)
    (classify : PreparedCountableFloorClassification ZC X L J ω κ U) :
    ∃ (N : Structure.{u}) (NZ : N.Models ZFDC) (κ w A : N.Domain), N.IsOmega w ∧
      Measurable_d (kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l NZ))) κ ∧ K7.Countable.Amorphous (ZFDC.models_zf_l NZ) w A ∧
      (∀ μ, N.mem μ A ↔ Nm_measure_d κ μ) := by
  let Z := ZFC.models_zf_l ZC
  obtain ⟨B,kap⟩ := kapConditionPool_exists Z X L J
  obtain ⟨R,O,rel⟩ := kapConditionOrder_exists Z B
  obtain ⟨H,hH⟩ := groundGroupSet_exists Z X L J B
  obtain ⟨z,hz,tag⟩ := kapGuardTag_exists Z B X L J H ω
  let P : KY.Order M := ⟨B,R,z,retag_order O rel hz⟩
  let basis := kaplanCountableBasis Z P tag hz kap rel hH hw eSmall empty unionSmall properSmall
  obtain ⟨b,bt,checks⟩ := (basis.system Z).checks Z
  obtain ⟨b',bt',fb'⟩ := basis.top
  have eb : b.val = b'.val := Z.1.eq_of_same_members _ _ (fun x =>
    ⟨((rel b'.val b.val).mp (bt b')).2.2 x,((rel b.val b'.val).mp (bt' b)).2.2 x⟩)
  have fixed F (hF : M.mem F H) : Entry_d M b.val b.val F := eb.symm ▸ fb' F hF
  have top p (hp : M.mem p P.B) : Entry_d M p b.val P.R := bt ⟨p,hp,fun eq => hz (show M.mem P.z P.B from eq ▸ hp)⟩
  obtain ⟨G,g,hb⟩ := P.through enumerate surj b
  let Wmod := model (basis.pool Z) G
  let Ex := extension_l M Z P.B P.R P.z G
  have fullZFC := preserves_zfc_l P.laws ZC g
  have fullZF := ZFC.models_zf_l fullZFC
  have wz := basis.zf Z g
  have wdc := kaplanCountableHS_satisfiesZFDC ZC P basis (fun _ _ => Iff.rfl)
    hw hwκ reg localReg hJ kap rel hz g hb fixed checks
  have closed := kaplanOmegaClosed ZC hw hwκ reg localReg hJ kap rel hz P.laws
  have dis := closed_distributive_l P.laws Z (ZFC.dc_l (kp_pair_l (ZF.modelsKP Z)) ZC hw) hw closed
  have idealUnion f (fn : Fn0_d ω J f) : ∃ D, M.mem D J ∧ ∀ i A x, M.mem i ω →
      Rd_entry_d i A f → M.mem x A → M.mem x D := by
    obtain ⟨D,ds,dr⟩ := kaplanSmall_union_sequence ZC hw hwκ reg localReg hJ hwκ
      (fun γ hγ => (localReg γ hγ).1) fn
    refine ⟨D,ds,fun i A x hi ia xa => ?_⟩
    have aJ := (fn0_function_l (ZF.modelsKP Z) fn).output_mem_of_pairMember ia
    exact (dr x).mpr ⟨((hJ A).mp aJ).1 x xa,i,A,hi,ia,xa⟩
  have closure (w₀ : Wmod.Domain) (ww : Wmod.IsOmega w₀) (X₀ : Wmod.Domain)
      (f₀ : Ex.Domain) (ff : Ex.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP fullZF)) f₀ w₀.val X₀.val) :
      ∃ v : Wmod.Domain, v.val = f₀ := by
    obtain ⟨j,jv,jf,ji⟩ := check_map_l P.laws Z g hb
    let e₀ : Wmod.Domain → Ex.Domain := Subtype.val
    have ei₀ : Function.Injective e₀ := fun _ _ h => Subtype.ext h
    have ef₀ (a : Wmod.Domain) (y : Ex.Domain) : Ex.mem y (e₀ a) ↔ ∃ c, Wmod.mem c a ∧ e₀ c = y := by
      constructor
      · intro hy
        obtain ⟨c,eq⟩ := transitive (basis.pool Z) Z g a hy
        exact ⟨c,by change c.val ∈ a.val; rw [eq]; exact hy,eq⟩
      · rintro ⟨c,h,rfl⟩; exact h
    have jw := image_omega_kp_l j ji jf Z (ZF.modelsKP fullZF) hw
    have eqw := KP.kp_omega_image_eq_l (ZF.modelsKP wz) (ZF.modelsKP fullZF) e₀ ei₀ ef₀ ww jw
    exact hsClosedUnderSequence ZC basis g hb dis fixed checks
      (fun ff hs => countableCommonSupport ZC P basis (X := X) (L := L) (fun _ _ => Iff.rfl) hw idealUnion ff hs)
      j jv jf ji X₀ f₀ (eqw ▸ ff)
  obtain ⟨k,hk,_,_⟩ := zf_check_l M Z b.property.1 κ
  obtain ⟨u,hu,_,_⟩ := zf_check_l M Z b.property.1 U
  obtain ⟨w,hwc,_,_⟩ := zf_check_l M Z b.property.1 ω
  obtain ⟨vκ,vk⟩ := valExists (G := G) (basis.pool Z) (checks κ k hk)
  obtain ⟨vU,vu⟩ := valExists (G := G) (basis.pool Z) (checks U u hu)
  obtain ⟨vω,vw⟩ := valExists (G := G) (basis.pool Z) (checks ω w hwc)
  obtain ⟨W,T,pool⟩ := kaplanCountableNicePool_exists (D := κ) Z P b.property.1
  obtain ⟨A,wA,hwA,am,SCell,ACell,orbit,cs⟩ := kaplanCountableHS_cellOrbit_of_split Z P basis tag (fun _ _ => Iff.rfl)
    hH kap rel unionSmall properSmall enumerate surj g fullZF pool fixed top hb hu hk checks hw
    eSmall empty large dis closure coordinates uNonempty shrink vk vu
    (ambient P kap rel hz g b.val k u hb top hk hu vκ.val vU.val vk.2 vu.2)
  obtain ⟨a,ha,hfull,ainj⟩ := check_map_l P.laws Z g hb
  have eqκ := qval_unique_l (ha κ k hk) vk.2
  have eqω := qval_unique_l (ha ω w hwc) vw.2
  have extOrd : Ex.IsOrdinal vκ.val :=
    eqκ ▸ (KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP fullZF) a ainj hfull (a := κ)).mp ok
  have extOm : Ex.IsOmega vω.val := eqω ▸ image_omega_kp_l a ainj hfull Z (ZF.modelsKP fullZF) hw
  let e : Wmod.Domain → Ex.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef (x : Wmod.Domain) (y : Ex.Domain) : Ex.mem y (e x) ↔ ∃ a, Wmod.mem a x ∧ e a = y := by
    constructor
    · intro h
      obtain ⟨a,eq⟩ := transitive (basis.pool Z) Z g x h
      exact ⟨a,by change a.val ∈ x.val; rw [eq]; exact h,eq⟩
    · rintro ⟨a,h,eq⟩
      exact eq ▸ h
  have wOrd : Wmod.IsOrdinal vκ :=
    (KP.kp_ord_image_l (ZF.modelsKP wz) (ZF.modelsKP fullZF) e ei ef (a := vκ)).mpr extOrd
  have eEq := KP.kp_omega_image_eq_l (ZF.modelsKP wz) (ZF.modelsKP fullZF) e ei ef hwA extOm
  have ωEq : wA = vω := ei eEq
  have hwκ' : Wmod.mem vω vκ := by
    change Ex.mem vω.val vκ.val
    exact eqκ ▸ eqω ▸ (hfull κ (a ω)).mpr ⟨ω,hwκ,rfl⟩
  let Pg : K7.GenericPresentation M := ⟨P.B,P.R,P.z,G,P.laws,g⟩
  have src : K7.Native.Source Z Pg X L J := ⟨kap,rel,hz⟩
  have idealSub (D : M.Domain) (hD : M.mem D J) : M.MemberSubset D X := ((hJ D).mp hD).1
  have emptyTop := kapCondition_top Z kap rel hH eSmall empty
  have bEq : b.val = emptyD := Z.1.eq_of_same_members _ _ (fun x => iff_of_false
    (fun hx => empty x (((rel emptyD b.val).mp (top emptyD emptyTop.1)).2.2 x hx)) (empty x))
  have bEmpty : ∀ x, ¬ M.mem x b.val := bEq.symm ▸ empty
  have cells i : ∃ C₁ t₁, CheckedConditionName (M := M) Pg.B b.val X C₁ t₁ ∧
    (∀ x p, Entry_d M x p C₁ ↔ M.mem x X ∧ M.mem p Pg.B ∧ Entry_d M x i.val p) ∧ Pg.Value t₁ (SCell i).val := by
    obtain ⟨C₁,t₁,c₁,rd,v⟩ := cs i
    exact ⟨C₁,t₁,c₁,rd,v.2⟩
  have determined : ∀ {μ ν : Wmod.Domain}, Nm_measure_d vκ μ → Nm_measure_d vκ ν →
      (∀ i, Wmod.mem (SCell i) μ ↔ Wmod.mem (SCell i) ν) → μ = ν :=
    fun {_ _} => K7.Native.countableDeterminedByKaplan src tag basis (fun _ _ => Iff.rfl)
      hH idealSub unionSmall hb bEmpty hk hu coordinates vk.2 vu.2 orbit cells
      (classify Pg src b.val k u hb bEmpty hk hu) large
  obtain ⟨V,D,avg,nv,extra,avoid,all,read,amD⟩ := K7.Countable.exactList wz hwA wOrd am orbit
    (ZFDC.dc_l wdc hwA) determined
  have meas : Measurable_d (kp_pair_l (ZF.modelsKP wz)) vκ :=
    ⟨ed_cardinal_l _ wz wOrd nv.ultra nv.nonprincipal nv.complete,
      wA,V,hwA,ωEq.symm ▸ hwκ',nv.ultra,nv.nonprincipal,nv.complete⟩
  exact ⟨Wmod,wdc,vκ,wA,D,hwA,meas,amD,all⟩



#print axioms allCountableAmorphous_from_Kaplan
end KM7

namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal LargeCardinal
open KY.Guarded Karagila7.Native
universe u
variable {M : Structure.{u}} {C : OrderedPairConvention}
variable (I : C.Interpretation M)

set_predicate CountableAmorphousNative_d / countable_amorphous_native_m (w A) in M using I :=
  ⟪¬ Formula.satisfies_cardinalLessOrEqual_iff(A,w) ∧ ∀ B, B ⊆ A → (Formula.satisfies_cardinalLessOrEqual_iff(B,w) ∨
    ∃ E, Formula.satisfies_cardinalLessOrEqual_iff(E,w) ∧ ∀ x ∈ A, x ∉ E → x ∈ B)⟫

set_predicate AllNormalCountableAmorphous_d / all_normal_countable_amorphous_m () in M using I :=
  ⟪∃ κ w A, Formula.satisfies_isOmega_iff(w) ∧ Measurable_d(κ) ∧
    countable_amorphous_native_sat_l(w,A) ∧ (∀ μ, μ ∈ A ↔ nm_measure_sat_l(κ,μ))⟫

noncomputable def bountyCountableAmorphous : Sentence :=
  Sentence.ofFormula (all_normal_countable_amorphous_m (C := kpair_convention_l)) all_normal_countable_amorphous_m_freeClosed
noncomputable def BountyCountableAmorphousTheory : SetTheory.Theory := fun s => ZFDC s ∨ s = bountyCountableAmorphous

theorem countableAmorphousSentence_sat (Z : M.Models ZF) : M.SatisfiesSentence bountyCountableAmorphous ↔
    ∃ κ w A, M.IsOmega w ∧ Measurable_d (kp_pair_l (ZF.modelsKP Z)) κ ∧
      K7.Countable.Amorphous Z w A ∧ (∀ μ, M.mem μ A ↔ Nm_measure_d κ μ) := by
  rw [bountyCountableAmorphous,Structure.satisfiesSentence_iff]
  constructor
  · intro h
    obtain ⟨z⟩ := M.nonempty
    exact (all_normal_countable_amorphous_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1
      ⟨Fin.elim0,fun _ => z⟩).mp (h (fun _ => z))
  · intro h f
    exact (all_normal_countable_amorphous_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ⟨Fin.elim0,f⟩).mpr h


theorem consistency_countable_amorphous_from_classified_ground (ZC : M.Models ZFC)
    (enumerate : Nat → M.Domain) (surj : Function.Surjective enumerate)
    {ω κ U : M.Domain} (hw : M.IsOmega ω) (ok : M.IsOrdinal κ) (hwκ : M.mem ω κ)
    (μ : Nm_measure_d κ U)
    (classify : let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))
      ∀ X J L, M.IsHartogsNumber I L ω → (∀ α, M.mem α X ↔ M.mem α κ ∧ M.mem ω α ∧
        M.IsRegularCardinal I α ∧ M.IsStrongLimitCardinal I α) →
        (∀ a, M.mem a J ↔ KaplanSmall_d κ X a) → PreparedCountableFloorClassification ZC X L J ω κ U) :
    Consistent BountyCountableAmorphousTheory := by
  let Z := ZFC.models_zf_l ZC
  let I := kp_pair_l (ZF.modelsKP Z)
  have meas : Measurable_d I κ := ⟨ed_cardinal_l I Z ok μ.ultra μ.nonprincipal μ.complete,
    ω,U,hw,hwκ,μ.ultra,μ.nonprincipal,μ.complete⟩
  have reg := meas.regular_l I Z
  obtain ⟨L,hL⟩ := ZF.exists_hartogsNumber Z I ω
  have lκ := hartogsOmega_below_inaccessible ZC hw hL hwκ reg (meas.strong_limit_l I ZC)
  obtain ⟨X,J,e,hX,hJ,large,he,eJ,unionSmall,properSmall,shrink⟩ :=
    kaplanActualGround_exists ZC hw ok hwκ μ
  have localReg γ (hγ : M.mem γ X) : M.mem ω γ ∧ M.IsRegularCardinal I γ :=
    ⟨((hX γ).mp hγ).2.1,((hX γ).mp hγ).2.2.1⟩
  have lb γ (hγ : M.mem γ X) := hartogsOmega_below_inaccessible ZC hw hL
    ((hX γ).mp hγ).2.1 ((hX γ).mp hγ).2.2.1 ((hX γ).mp hγ).2.2.2
  have head := kaplanCountableHeadLaw_actual ZC hw ok hwκ μ hX lb hJ
  have fusion := countableFusionLawOfHead ZC hw ok hwκ μ hX lκ hJ head
  obtain ⟨N,NZ,k,w,A,ww,nm,am,all⟩ := allCountableAmorphous_from_Kaplan ZC enumerate surj hw ok hwκ
    reg localReg hJ (hL.not_cardinalLessOrEqual (ZF.modelsKP Z)) (fun x hx => ((hX x).mp hx).1)
    ⟨κ,μ.ultra.1.2.1⟩ eJ he unionSmall properSmall shrink (splitLawOfFusion ZC μ ok large fusion)
    (classify X J L hL hX hJ)
  apply FirstOrderSemantics.consistent_l (M := N)
  refine ⟨NZ.1,fun s h => ?_⟩
  rcases h with h|rfl
  · exact NZ.2 s h
  · exact (countableAmorphousSentence_sat (ZFDC.models_zf_l NZ)).mpr ⟨k,w,A,ww,nm,am,all⟩

#print axioms countableAmorphousSentence_sat
#print axioms consistency_countable_amorphous_from_classified_ground
end KM7
