import KM7AmorphousFamilySupplement
import KM7FloorCaptureSupplement
import KM7ExactList
import Karagila7Kaplan.Distinct
import Karagila7Kaplan.NativeCellAction
import KM7HSFloor
import KM7NoTournament
import KM7Average

/-! Third supplement, proving the complete original symmetric-model amorphousness deduction conditional on the explicit cited Kaplan upper classification in prepared ZFC grounds. The gap-forcing and unique-normal-measure ground preparation reference results are NOT yet proved. No DC claim. The verified statement is `KM7.consistency_amorphous_from_classified_ground`. -/


set_option autoImplicit false

namespace Karagila7.Native

open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing.Internal LargeCardinal
open KY.Guarded
universe u
variable {M : Structure.{u}}
variable (Z : M.Models ZF)
local_alias "I" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP Z))
include Z
variable {X J H ω : M.Domain}

/-! Adapted from the collaborator's `SplitAssembly.lean` normality and
distinctness proof, adding the actual amorphous orbit conclusion. -/
theorem kaplanHS_cellOrbit_of_split (P : KY.Order M)
    (basis : KY.Guarded.Basis kaplanGuard P H (KaplanSupport Z ω J))
    (tag : KapGuardTag_d (M := M) P.z P.B X ω J H ω)
    (level : ∀ d F, basis.level d F ↔
      CoordSupportLevel (M := M) X ω J P.B d.labels d.coords F)
    (hH : ∀ F, M.mem F H ↔ GroupGraphCode_d (M := M) X ω J P.B F)
    (kap : ∀ p, M.mem p P.B ↔ KapCondition_d I X ω J p)
    (rel : ∀ p q, Entry_d M p q P.R ↔ M.mem p P.B ∧ M.mem q P.B ∧ M.MemberSubset q p)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (properSmall : ∀ K, M.mem K J → ∃ x, M.mem x X ∧ ¬ M.mem x K)
    (enumerate : Nat → M.Domain) (surj : Function.Surjective enumerate)
    {G : M.Domain → Prop} (gen : Generic_d M P.B P.R P.z G)
    (fullZF : (extension_l M Z P.B P.R P.z G).Models ZF)
    {b D W T U u k e : M.Domain} (pool : KaplanNicePool (M := M) P b D W T)
    (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (top : ∀ p, M.mem p P.B → Entry_d M p b P.R)
    (hb : G b) (hU : Check_d M b U u) (hK : Check_d M b D k)
    (checkHS : ∀ d s, Check_d M b d s → Allowed (hsGuard kaplanGuard) P s)
    (hw : M.IsOmega ω) (eJ : M.mem e J) (empty : ∀ x, ¬ M.mem x e)
    (coordinates : M.MemberSubset X D) (unonempty : ∃ V, M.mem V U)
    (shrink : ∀ K, M.mem K J → ∀ Y, M.mem Y U → ∃ Y', M.mem Y' U ∧
      ∀ x, M.mem x Y' → M.mem x Y ∧ ¬ M.mem x K)
    {κ U₀ : (model (basis.pool Z) G).Domain}
    (vk : value (basis.pool Z) k κ) (vu : value (basis.pool Z) u U₀)
    (ambient : ∀ i, M.mem i ω → ∀ C S s,
      CheckedConditionName (M := M) P.B b X C S →
      (∀ x p, Entry_d M x p C ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i p) →
      Qval_d M P.B P.R P.z G S s →
      SplitMeasure (N := extension_l M Z P.B P.R P.z G) κ.val U₀.val s) :
    ∃ A w : (model (basis.pool Z) G).Domain,
      (model (basis.pool Z) G).IsOmega w ∧
      K7.Amorphous (basis.zf Z gen) w A ∧
      ∃ (SCell ACell : {i : M.Domain // M.mem i ω} → (model (basis.pool Z) G).Domain),
        K7.CellOrbit κ A SCell ACell ∧ ∀ i, ∃ C a,
          CheckedConditionName (M := M) P.B b X C a ∧
          (∀ x p, Entry_d M x p C ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i.val p) ∧
          value (basis.pool Z) a (SCell i) := by
  let Wmod := model (basis.pool Z) G
  let Ex := extension_l M Z P.B P.R P.z G
  have hb' := gen.proper b hb
  obtain ⟨S,f,N,t,hf,rf,rS,cells,orbit,tn,ht⟩ :=
    kaplanHS_labelFamily Z P basis tag pool rel top fixB hb'.1 hb'.2 hU hw eJ empty
  have total i (hi : M.mem i ω) : ∃ v, Entry_d M i v f :=
    (hf.2.2 i hi).elim fun v h => ⟨v,h.2⟩
  have single i t μ (hi : M.mem i ω) (hit : Entry_d M i t f)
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
    have nμ := kaplanHS_generator_normal Z P basis gen fullZF pool hb fixB checkHS hK ng vk vu hs hμ Ufull nu df
    have trace y : Wmod.mem y μ ↔ Ex.mem y.val Ufull := by
      rw [df]
      exact (kaplanGenerator_internal_membership Z P basis gen pool hb fixB checkHS hK ng vk vu hs hμ y).trans
        (and_congr ⟨fun h x hx => by
            obtain ⟨w,he⟩ := transitive (basis.pool Z) Z gen y hx
            exact he ▸ h w (by change w.val ∈ y.val; rw [he]; exact hx),
          fun h x hx => h x.val hx⟩
          (kaplanFoundedBy_transitive Z basis gen U₀ s y).symm)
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
  have normal i v μ (hi : M.mem i ω) (hit : Entry_d M i v f) (val : value (basis.pool Z) v μ) :
      Nm_measure_d (M := Wmod) κ μ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := single i v μ hi hit val
    exact h
  have dist i j v w (μ ν : Wmod.Domain) (hi : M.mem i ω) (hj : M.mem j ω) (ne : i ≠ j)
      (hiv : Entry_d M i v f) (hjw : Entry_d M j w f)
      (vμ : value (basis.pool Z) v μ) (vν : value (basis.pool Z) w ν) : μ ≠ ν := by
    obtain ⟨Ci,a,si,Ui,ci,ri,vsi,_,ai,tri,_⟩ := single i v μ hi hiv vμ
    obtain ⟨Cj,c,sj,Uj,cj,rj,vsj,nj,aj,trj,_⟩ := single j w ν hj hjw vν
    exact kaplanGenerator_distinct Z P basis gen kap rel hb ne ci cj ri rj vsi vsj nj ai aj tri trj
  have on v (hv : M.mem v S) : ∃ i, Entry_d M i v f := by
    obtain ⟨i,hi,h⟩ := (rS v).mp hv
    exact ⟨i,(rf i v).mpr ⟨hi,h⟩⟩
  obtain ⟨A,_,cover,w,ww,am⟩ := kaplanHS_amorphousOrbit Z P basis level hH kap rel unionSmall properSmall
    enumerate surj gen pool fixB top hU hw shrink hf on cells orbit tn ht dist
  classical
  let Labels := {i : M.Domain // M.mem i ω}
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

#print axioms kaplanHS_cellOrbit_of_split
end Karagila7.Native


/-! An actual projected generic floor captures the bounded trace of any
supported hereditary-symmetric name. In particular, a normal measure's
trace is an actual normal measure in that ZFC floor, not an external class. -/
set_option autoImplicit false
namespace K7.Native.Projection
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal Karagila7.Native KY.Guarded LargeCardinal
universe u
variable {M : Structure.{u}} {P : GenericPresentation M} {X L J E r C A R f H ω D : M.Domain}
variable {Z : M.Models ZF}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem actualTraceRich (F : Projection Z P X L J E r C A R f)
    (tag : KapGuardTag_d (M := M) P.z P.B X L J H ω)
    (basis : KaplanBasis P Z H ω J)
    (fin : Finite_d I ω E)
    (hH : ∀ U, M.mem U H ↔ GroupGraphCode_d (M := M) X L J P.B U)
    (hD : M.mem D J) (dx : M.MemberSubset D X)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J) :
    ∃ K, ∃ π : InverseProjection P (F.strict.projected Z) K,
      ∃ e : F.quotient.Domain → (symmetric P Z basis).Domain,
      (∀ s p, Entry_d M s p K ↔ Entry_d M p s f) ∧
      (∀ x, (e x).val = π.embed Z x) ∧ Function.Injective e ∧
      (∀ x y, (symmetric P Z basis).mem y (e x) ↔ ∃ z, F.quotient.mem z x ∧ e z = y) ∧
      ∀ (U : (symmetric P Z basis).Domain) (b : M.Domain),
        P.Value b U.val →
        (∀ V, M.mem V H → CoordSupportLevel (M := M) X L J P.B E D V → Nmap_d M V b b) →
        ∀ w : F.quotient.Domain, (∀ x, (symmetric P Z basis).mem (e x) U → F.quotient.mem x w) →
        ∃ T : F.quotient.Domain, ∀ x, F.quotient.mem x T ↔ (symmetric P Z basis).mem (e x) U := by
  obtain ⟨J₀,jπ,jstab⟩ := F.localRepair Z hH basis.act hD dx unionSmall
  obtain ⟨K,rev,π⟩ := F.inverseGraph
  obtain ⟨e,inj,full,eVal⟩ := F.hsFloor tag basis fin π rev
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

#print axioms actualTraceRich
end K7.Native.Projection

namespace K7.Native.Projection
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal Karagila7.Native KY.Guarded
universe u
variable {M : Structure.{u}} {P : GenericPresentation M} {X L J E r C A R f K b : M.Domain}
variable {Z : M.Models ZF}

/-- The literal empty condition is the common check-name coefficient of
all finite projections. The fiber of the projected top is a singleton. -/
theorem emptyTop (F : Projection Z P X L J E r C A R f) (hb : P.G b)
    (empty : ∀ x, ¬ M.mem x b) (rev : ∀ s p, Entry_d M s p K ↔ Entry_d M p s f) :
    (F.strict.projected Z).G b ∧ ∀ p, Entry_d M b p K ↔ p = b := by
  have hb' := P.gen.proper b hb
  obtain ⟨s,bs⟩ := F.strict.total b hb'.1 hb'.2
  have hs := (F.graph b s).mp bs
  have sb : s = b := Z.1.eq_of_same_members s b (fun x => iff_of_false (fun hx => by
    obtain ⟨a,c,tag⟩ := ((F.pool s).mp hs.2.1).1.1.1 x hx
    obtain ⟨d,ad,_⟩ := (hs.2.2 a c).mp ⟨x,tag,hx⟩
    obtain ⟨w,_,wb⟩ := ad
    exact empty w wb) (empty x))
  subst s
  refine ⟨⟨b,hb,bs⟩,fun p => (rev b p).trans ?_⟩
  constructor
  · intro pb
    obtain ⟨hp,_,cp⟩ := (F.graph p b).mp pb
    apply Z.1.eq_of_same_members p b
    intro x
    refine iff_of_false (fun hx => ?_) (empty x)
    obtain ⟨a,c,tag⟩ := ((F.src.pool p).mp hp).1.1.1 x hx
    obtain ⟨d,_,cd⟩ := F.cut.total c
    obtain ⟨w,_,hw⟩ := (cp a d).mpr ⟨c,⟨x,tag,hx⟩,cd⟩
    exact empty w hw
  · rintro rfl
    exact bs

/-- Every ground checked value has a preimage in the actual floor. -/
theorem groundInFloor (F : Projection Z P X L J E r C A R f)
    (hb : P.G b) (empty : ∀ x, ¬ M.mem x b)
    (π : InverseProjection P (F.strict.projected Z) K)
    (rev : ∀ s p, Entry_d M s p K ↔ Entry_d M p s f)
    {g t : M.Domain} (cg : Check_d M b g t) {x : P.Space} (vx : P.Value t x) :
    ∃ y : F.quotient.Domain, (F.strict.projected Z).Value t y ∧ π.embed Z y = x := by
  obtain ⟨qb,top⟩ := F.emptyTop hb empty rev
  obtain ⟨y,vy⟩ := name_value_l (R := R) (z := A) (U := (F.strict.projected Z).G)
    (check_name_l M (check_range_l M Z) ((F.strict.projected Z).gen.proper b qb).1 cg)
  exact ⟨y,vy,qval_unique_l (π.groundCheck Z top vy cg cg) vx⟩

#print axioms emptyTop
#print axioms groundInFloor
end K7.Native.Projection

namespace K7.Native.Projection
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal Karagila7.Native KY.Guarded
universe u
variable {M : Structure.{u}} {P : GenericPresentation M} {X L J E r C A R f K b : M.Domain}
variable {Z : M.Models ZF}

/-- Under the actual projection a named letter's cell is unchanged. This
is equality of its interpreted values, not a syntactic name identity. -/
theorem namedCellImage (F : Projection Z P X L J E r C A R f)
    (hb : P.G b) (empty : ∀ x, ¬ M.mem x b)
    (π : InverseProjection P (F.strict.projected Z) K)
    (rev : ∀ s p, Entry_d M s p K ↔ Entry_d M p s f)
    {i C₁ t₁ : M.Domain} (hi : M.mem i E)
    (cell : CheckedConditionName (M := M) P.B b X C₁ t₁)
    (rd : ∀ x p, Entry_d M x p C₁ ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i p)
    {s : P.Space} (vs : P.Value t₁ s) :
    ∃ (C₂ t₂ : M.Domain) (y : F.quotient.Domain), CheckedConditionName (M := M) A b X C₂ t₂ ∧
      (∀ x p, Entry_d M x p C₂ ↔ M.mem x X ∧ M.mem p A ∧ Entry_d M x i p) ∧
      (F.strict.projected Z).Value t₂ y ∧ π.embed Z y = s := by
  let Q := F.strict.projected Z
  obtain ⟨qb,top⟩ := F.emptyTop hb empty rev
  have pb := (P.gen.proper b hb).1
  have qb' := (Q.gen.proper b qb).1
  obtain ⟨j,jv,jf,ji⟩ := check_map_l P.ord Z P.gen hb
  obtain ⟨l,lv,lf,li⟩ := check_map_l Q.ord Z Q.gen qb
  have bridge d : π.embed Z (l d) = j d := by
    obtain ⟨a,ha,_,_⟩ := zf_check_l M Z pb d
    exact qval_unique_l (π.groundCheck Z top (lv d a ha) ha ha) (jv d a ha)
  obtain ⟨C₂,t₂,cell₂,rd₂⟩ := nativeCell_exists Z X A i qb'
  obtain ⟨y,vy⟩ := name_value_l (R := R) (z := A) (U := Q.G) cell₂.name
  have label (d : M.Domain) : (∃ p, P.G p ∧ Entry_d M d i p) ↔ ∃ a, Q.G a ∧ Entry_d M d i a := by
    constructor
    · rintro ⟨p,gp,di⟩
      obtain ⟨a,pa⟩ := F.strict.total p (P.gen.proper p gp).1 (P.gen.proper p gp).2
      exact ⟨a,⟨p,gp,pa⟩,(((F.graph p a).mp pa).2.2 d i).mpr ⟨i,di,.inl ⟨hi,rfl⟩⟩⟩
    · rintro ⟨a,⟨p,gp,pa⟩,di⟩
      obtain ⟨j,dj,ji'⟩ := (((F.graph p a).mp pa).2.2 d i).mp di
      rcases ji' with ⟨_,eq⟩|⟨_,eq⟩
      · exact ⟨p,gp,eq ▸ dj⟩
      · exact (F.cut.outside (eq.symm ▸ hi)).elim
  refine ⟨C₂,t₂,y,cell₂,rd₂,vy,?_⟩
  have EZ := preserves_zf_l P.ord Z P.gen
  apply EZ.1.eq_of_same_members
  intro v
  constructor
  · intro hv
    obtain ⟨w,wy,ev⟩ := (π.full Z y v).mp hv
    obtain ⟨d,dx,dw,a,ga,da⟩ := (checkedConditionName_value Z Q.ord Q.gen qb' cell₂ l lv vy w).mp wy
    obtain ⟨p,gp,dp⟩ := (label d).mpr ⟨a,ga,((rd₂ d a).mp da).2.2⟩
    exact (checkedConditionName_value Z P.ord P.gen pb cell j jv vs v).mpr
      ⟨d,dx,(bridge d).symm.trans ((congrArg (π.embed Z) dw).trans ev),p,gp,(rd d p).mpr ⟨dx,(P.gen.proper p gp).1,dp⟩⟩
  · intro hv
    obtain ⟨d,dx,dv,p,gp,dp⟩ := (checkedConditionName_value Z P.ord P.gen pb cell j jv vs v).mp hv
    obtain ⟨a,ga,da⟩ := (label d).mp ⟨p,gp,((rd d p).mp dp).2.2⟩
    have wy := (checkedConditionName_value Z Q.ord Q.gen qb' cell₂ l lv vy (l d)).mpr
      ⟨d,dx,rfl,a,ga,(rd₂ d a).mpr ⟨dx,(Q.gen.proper a ga).1,da⟩⟩
    exact (π.full Z y v).mpr ⟨l d,wy,(bridge d).trans dv⟩

#print axioms namedCellImage
end K7.Native.Projection

namespace K7.Native.Projection
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal Karagila7.Native KY.Guarded LargeCardinal
universe u
variable {M : Structure.{u}} {P : GenericPresentation M} {X L J E r C A R f H ω D b κ U k u : M.Domain}
variable {Z : M.Models ZF}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem concreteFloor (F : Projection Z P X L J E r C A R f)
    (tag : KapGuardTag_d (M := M) P.z P.B X L J H ω)
    (basis : KaplanBasis P Z H ω J)
    (fin : Finite_d I ω E)
    (hH : ∀ V, M.mem V H ↔ GroupGraphCode_d (M := M) X L J P.B V)
    (hD : M.mem D J) (dx : M.MemberSubset D X)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (hb : P.G b) (empty : ∀ x, ¬ M.mem x b)
    (ck : Check_d M b κ k) (cu : Check_d M b U u) (coordinates : M.MemberSubset X κ)
    {vκ vU : (symmetric P Z basis).Domain} (vk : P.Value k vκ.val) (vu : P.Value u vU.val)
    (SCell : {i : M.Domain // M.mem i L} → (symmetric P Z basis).Domain)
    (cells : ∀ i, ∃ C₁ t₁, CheckedConditionName (M := M) P.B b X C₁ t₁ ∧
      (∀ x p, Entry_d M x p C₁ ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i.val p) ∧ P.Value t₁ (SCell i).val) :
    ∃ T : K7.Floor vκ SCell, T.e T.ground = vU ∧ (∀ i, T.named i ↔ M.mem i.val E) ∧
      ∀ (V : (symmetric P Z basis).Domain) (t : M.Domain), P.Value t V.val →
        (∀ a, M.mem a H → CoordSupportLevel (M := M) X L J P.B E D a → Nmap_d M a t t) →
        ((symmetric P Z basis).MemberSubset V vκ → ∃ x, T.e x = V) ∧
        (Nm_measure_d (M := symmetric P Z basis) vκ V → T.HasTrace V) := by
  classical
  let W := symmetric P Z basis
  let Q := F.strict.projected Z
  have WZ := basis.zf Z P.gen
  have NZ := F.zf
  obtain ⟨K,π,e,rev,eVal,inj,full,capture⟩ := F.actualTraceRich tag basis fin hH hD dx unionSmall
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
  refine ⟨T,uuEq,fun _ => Iff.rfl,?_⟩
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

#print axioms concreteFloor
end K7.Native.Projection

namespace K7.Native.Projection
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal Karagila7.Native KY.Guarded LargeCardinal
universe u
variable {M : Structure.{u}} {P : GenericPresentation M} {X L J E r C A R f H ω D b κ U k u : M.Domain}
variable {Z : M.Models ZF}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Exact remaining external theorem: for this particular ZFC projected
Kaplan generic, with the designated checked ground normal measure, every
normal measure is generated by the ground measure and one literal cell.
This is the upper-bound part of Kaplan Theorem 0.2 for a unique normal
ground measure after Cohen preparation, not an added axiom. -/
def FloorClassification (F : Projection Z P X L J E r C A R f) (b k u : M.Domain) : Prop :=
  let Q := F.strict.projected Z
  ∀ (kk uu : F.quotient.Domain), Q.Value k kk → Q.Value u uu →
    ∀ ν : F.quotient.Domain, Nm_measure_d kk ν →
    ∃ (i C₀ t₀ : M.Domain) (Y : F.quotient.Domain), M.mem i C ∧
      CheckedConditionName (M := M) A b X C₀ t₀ ∧
      (∀ x p, Entry_d M x p C₀ ↔ M.mem x X ∧ M.mem p A ∧ Entry_d M x i p) ∧
      Q.Value t₀ Y ∧ K7.Generated kk uu Y ν

theorem concreteFloorWithKaplan (F : Projection Z P X L J E r C A R f)
    (tag : KapGuardTag_d (M := M) P.z P.B X L J H ω)
    (basis : KaplanBasis P Z H ω J)
    (fin : Finite_d I ω E)
    (hH : ∀ V, M.mem V H ↔ GroupGraphCode_d (M := M) X L J P.B V)
    (hD : M.mem D J) (dx : M.MemberSubset D X)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (hb : P.G b) (empty : ∀ x, ¬ M.mem x b)
    (ck : Check_d M b κ k) (cu : Check_d M b U u) (coordinates : M.MemberSubset X κ)
    {vκ vU : (symmetric P Z basis).Domain} (vk : P.Value k vκ.val) (vu : P.Value u vU.val)
    (SCell : {i : M.Domain // M.mem i L} → (symmetric P Z basis).Domain)
    (cells : ∀ i, ∃ C₁ t₁, CheckedConditionName (M := M) P.B b X C₁ t₁ ∧
      (∀ x p, Entry_d M x p C₁ ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i.val p) ∧ P.Value t₁ (SCell i).val)
    (classify : FloorClassification F b k u) :
    ∃ T : K7.Floor vκ SCell, T.Kaplan ∧ T.e T.ground = vU ∧ (∀ i, T.named i ↔ M.mem i.val E) ∧
      ∀ (V : (symmetric P Z basis).Domain) (t : M.Domain), P.Value t V.val →
        (∀ a, M.mem a H → CoordSupportLevel (M := M) X L J P.B E D a → Nmap_d M a t t) →
        ((symmetric P Z basis).MemberSubset V vκ → ∃ x, T.e x = V) ∧
        (Nm_measure_d (M := symmetric P Z basis) vκ V → T.HasTrace V) := by
  classical
  let W := symmetric P Z basis
  let Q := F.strict.projected Z
  have WZ := basis.zf Z P.gen
  have NZ := F.zf
  obtain ⟨K,π,e,rev,eVal,inj,full,capture⟩ := F.actualTraceRich tag basis fin hH hD dx unionSmall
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

#print axioms concreteFloorWithKaplan
end K7.Native.Projection


/-! Actual assembly of common finite floors. The only remaining imported
mathematical input for the symmetric argument is the specific Kaplan
upper classification of projected ZFC generics, explicitly named below. -/
set_option autoImplicit false
namespace K7.Native
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal Karagila7.Native KY.Guarded LargeCardinal
universe u
variable {M : Structure.{u}} {P : GenericPresentation M}
variable {X J H ω b κ U k u : M.Domain} {Z : M.Models ZF}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable (src : Source Z P X ω J)
variable (tag : KapGuardTag_d (M := M) P.z P.B X ω J H ω)
variable (basis : KaplanBasis P Z H ω J)
variable (level : ∀ d F, basis.level d F ↔ CoordSupportLevel (M := M) X ω J P.B d.labels d.coords F)
variable (hH : ∀ V, M.mem V H ↔ GroupGraphCode_d (M := M) X ω J P.B V)
variable (idealSub : ∀ D, M.mem D J → M.MemberSubset D X)
variable (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
variable (hb : P.G b) (empty : ∀ x, ¬ M.mem x b) (hw : M.IsOmega ω)
variable (ck : Check_d M b κ k) (cu : Check_d M b U u) (coordinates : M.MemberSubset X κ)
local_alias "W" => symmetric P Z basis
variable {vκ vU B : W.Domain} (vk : P.Value k vκ.val) (vu : P.Value u vU.val)
variable {SCell ACell : {i : M.Domain // M.mem i ω} → W.Domain}
variable (orbit : K7.CellOrbit vκ B SCell ACell)
variable (cells : ∀ i, ∃ C₁ t₁, CheckedConditionName (M := M) P.B b X C₁ t₁ ∧
      (∀ x p, Entry_d M x p C₁ ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i.val p) ∧ P.Value t₁ (SCell i).val)
variable (classify : ∀ E r C A R f, ∀ F : Projection Z P X ω J E r C A R f,
      Finite_d I ω E → F.FloorClassification b k u)
include src tag level hH idealSub unionSmall hb empty hw ck cu coordinates vk vu orbit cells classify

/-- Comparison in one actual common floor, using a shared support for the
three names. No preexisting Tower.Covers or Tower.Captures is assumed. -/
theorem determinedByKaplan {μ ν : W.Domain} (nμ : Nm_measure_d vκ μ) (nν : Nm_measure_d vκ ν)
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
    obtainₛ E,hE := ⟪i ∈ d.labels | i ∈ ω⟫
    have fin : Finite_d I ω E := ZF.finite_subset_l I Z d.finite (fun i hi => ((hE i).mp hi).1)
    obtain ⟨r,_,hr,_,out,_,_⟩ := two_omega_outside_finite Z hw fin
    obtain ⟨C,A,R,f,F⟩ := projectGround Z src (fun i hi => ((hE i).mp hi).2) hr out
    have refineLevel V (hV : CoordSupportLevel (M := M) X ω J P.B E d.coords V) : basis.level d V := by
      obtain ⟨Q,perm,ev,act,fix⟩ := hV
      exact (level d V).mpr ⟨Q,perm,ev,act,fix.1,fun x i j hx hi ij =>
        fix.2 x i j hx ((hE i).mpr ⟨hi,(perm.bounds x i j ij).2.1⟩) ij⟩
    obtain ⟨T,kap,_,_,capture⟩ := F.concreteFloorWithKaplan tag basis fin hH d.small (idealSub _ d.small) unionSmall
      hb empty ck cu coordinates vk vu SCell cells (classify E r C A R f F fin)
    have fixμ V (hV : M.mem V H) (st : CoordSupportLevel (M := M) X ω J P.B E d.coords V) :=
      hμ V hV (ref' V hV ((refineAll V hV (refineLevel V st)).1)).1
    have fixν V (hV : M.mem V H) (st : CoordSupportLevel (M := M) X ω J P.B E d.coords V) :=
      hν V hV (ref' V hV ((refineAll V hV (refineLevel V st)).1)).2
    have fixY V (hV : M.mem V H) (st : CoordSupportLevel (M := M) X ω J P.B E d.coords V) :=
      hY V hV (refineAll V hV (refineLevel V st)).2
    obtain ⟨Y',rfl⟩ := (capture Y y vy.2 fixY).1 sub
    exact T.compare WZ kap orbit.bounds orbit.disjoint nμ nν same
      ((capture μ a va.2 fixμ).2 nμ) ((capture ν c vc.2 fixν).2 nν) Y'
  · exact iff_of_false (fun h => sub (nμ.ultra.1.1 Y h)) (fun h => sub (nν.ultra.1.1 Y h))

/-- Complete symmetric-model exact-list argument, conditional precisely on
the actual projected Kaplan classification, not on an assumed Tower.
The remaining theorem from the reference must still be formalized. -/
theoremₛ exactListByKaplan {w : W.Domain} (ww : W.IsOmega w) (ok : W.IsOrdinal vκ)
    (am : K7.Amorphous (basis.zf Z P.gen) w B) :
    ∃ V D₀ : W.Domain, K7.IsAverage (basis.zf Z P.gen) w B vκ V ∧ Nm_measure_d vκ V ∧
      ¬ W.mem V B ∧ (∀ i, ¬ W.mem (SCell i) V) ∧
      (∀ x, W.mem x D₀ ↔ Nm_measure_d vκ x) ∧
      (∀ x, W.mem x D₀ ↔ W.mem x B ∨ x = V) ∧ K7.Amorphous (basis.zf Z P.gen) w D₀ := by
  classical
  let WZ := basis.zf Z P.gen
  have determined : ∀ {μ ν : W.Domain}, Nm_measure_d vκ μ → Nm_measure_d vκ ν → (∀ i, W.mem (SCell i) μ ↔ W.mem (SCell i) ν) → μ = ν := fun {_ _} => determinedByKaplan src tag basis level hH idealSub unionSmall hb empty hw ck cu coordinates vk vu orbit cells classify
  obtain ⟨U,avg⟩ := K7.averageExists WZ w B vκ
  have nu := K7.cofiniteNormalMeasure WZ ww am orbit.measures avg ok
  have avoid := orbit.rejects WZ ww am avg
  obtainₛ sing,hp := ⟪{U}⟫
  obtainₛ D₀,hd := ⟪B ∪ sing⟫
  have read (V) : W.mem V D₀ ↔ W.mem V B ∨ V = U := (hd V).trans (or_congr Iff.rfl (hp V))
  refine ⟨U,D₀,avg,nu,orbit.extra WZ ww am avg,avoid,?_,read,?_⟩
  · intro V
    refine (read V).trans ⟨fun h => h.elim (orbit.measures V) (fun e => e ▸ nu),fun nv => ?_⟩
    by_cases hit : ∃ i, W.mem (SCell i) V
    · obtain ⟨i,hi⟩ := hit
      have eq := determined nv (orbit.normal i) (fun j =>
        ⟨fun h => by
          have e : i = j := Classical.byContradiction
            (fun ne => noDisjoint nv hi h (orbit.disjoint i j ne))
          exact e ▸ orbit.hit i,
        fun h => orbit.sameCell h ▸ hi⟩)
      exact .inl ((orbit.all V).mpr ⟨i,eq.symm⟩)
    · exact .inr (determined nv nu
        (fun i => iff_of_false (fun h => hit ⟨i,h⟩) (avoid i)))
  · let I₀ := kp_pair_l (ZF.modelsKP WZ)
    refine ⟨fun fin => am.1 (ZF.finite_subset_l I₀ WZ fin (fun x hx => (read x).mpr (.inl hx))),?_⟩
    intro X sub
    obtainₛ Y,hy := ⟪x ∈ B | x ∈ X⟫
    rcases am.2 Y (fun y h => ((hy y).mp h).1) with fin|⟨E,ef,big⟩
    · obtainₛ R,hr := ⟪Y ∪ sing⟫
      have rf := ZF.finite_insert_l I₀ WZ ww fin (fun x => (hr x).trans (or_congr Iff.rfl (hp x)))
      exact .inl (ZF.finite_subset_l I₀ WZ rf (fun x hx => (hr x).mpr
        (((read x).mp (sub x hx)).imp (fun xb => (hy x).mpr ⟨xb,hx⟩) (hp x).mpr)))
    · obtainₛ R,hr := ⟪E ∪ sing⟫
      have rf := ZF.finite_insert_l I₀ WZ ww ef (fun x => (hr x).trans (or_congr Iff.rfl (hp x)))
      refine .inr ⟨R,rf,fun x hx hn => ?_⟩
      have xb := ((hd x).mp hx).resolve_right (fun h => hn ((hr x).mpr (.inr h)))
      exact ((hy x).mp (big x xb (fun h => hn ((hr x).mpr (.inl h))))).2

#print axioms determinedByKaplan
#print axioms exactListByKaplan
end K7.Native


/-! Final symmetric-model statement conditional on the precise cited
Kaplan floor classification. Ground preparation and this reference result
are not claimed to have been formalized by this theorem. -/
set_option autoImplicit false
namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal LargeCardinal
open KY.Guarded Karagila7.Native
universe u
variable {M : Structure.{u}}

/-- The exact remaining reference law for a *prepared ground*. It is not
asserted for an arbitrary measurable ground with many normal measures. -/
def PreparedFloorClassification (ZC : M.Models ZFC) (X J ω κ U : M.Domain) : Prop :=
  let Z := ZFC.models_zf_l ZC
  ∀ (P : K7.GenericPresentation M), K7.Native.Source Z P X ω J → ∀ b k u,
    P.G b → (∀ x, ¬ M.mem x b) → Check_d M b κ k → Check_d M b U u →
    ∀ E r C A R f, ∀ F : K7.Native.Projection Z P X ω J E r C A R f,
      Finite_d (kp_pair_l (ZF.modelsKP Z)) ω E → F.FloorClassification b k u

theorem allAmorphous_from_Kaplan (ZC : M.Models ZFC)
    (enumerate : Nat → M.Domain) (surj : Function.Surjective enumerate)
    {X J ω κ U emptyD : M.Domain}
    (hw : M.IsOmega ω) (ok : M.IsOrdinal κ) (hwκ : M.mem ω κ)
    (coordinates : M.MemberSubset X κ) (uNonempty : ∃ V, M.mem V U)
    (eSmall : M.mem emptyD J) (empty : ∀ x, ¬ M.mem x emptyD)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (properSmall : ∀ K, M.mem K J → ∃ x, M.mem x X ∧ ¬ M.mem x K)
    (shrink : ∀ K, M.mem K J → ∀ Y, M.mem Y U → ∃ Y', M.mem Y' U ∧
      ∀ x, M.mem x Y' → M.mem x Y ∧ ¬ M.mem x K)
    (idealSub : ∀ A, M.mem A J → M.MemberSubset A X)
    (ambient : KaplanAmbientSplitLaw ZC X J ω κ U)
    (classify : PreparedFloorClassification ZC X J ω κ U) :
    ∃ (N : Structure.{u}) (NZ : N.Models ZF) (κ w A : N.Domain), N.IsOmega w ∧
      Measurable_d (kp_pair_l (ZF.modelsKP NZ)) κ ∧ K7.Amorphous NZ w A ∧
      (∀ μ, N.mem μ A ↔ Nm_measure_d κ μ) := by
  let Z := ZFC.models_zf_l ZC
  obtain ⟨B,kap⟩ := kapConditionPool_exists Z X ω J
  obtain ⟨R,O,rel⟩ := kapConditionOrder_exists Z B
  obtain ⟨H,hH⟩ := groundGroupSet_exists Z X ω J B
  obtain ⟨z,hz,tag⟩ := kapGuardTag_exists Z B X ω J H ω
  let P : KY.Order M := ⟨B,R,z,retag_order O rel hz⟩
  let basis := kaplanBasis Z P tag hz kap rel hH hw eSmall empty unionSmall properSmall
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
  obtain ⟨k,hk,_,_⟩ := zf_check_l M Z b.property.1 κ
  obtain ⟨u,hu,_,_⟩ := zf_check_l M Z b.property.1 U
  obtain ⟨w,hwc,_,_⟩ := zf_check_l M Z b.property.1 ω
  obtain ⟨vκ,vk⟩ := valExists (G := G) (basis.pool Z) (checks κ k hk)
  obtain ⟨vU,vu⟩ := valExists (G := G) (basis.pool Z) (checks U u hu)
  obtain ⟨vω,vw⟩ := valExists (G := G) (basis.pool Z) (checks ω w hwc)
  obtain ⟨W,T,pool⟩ := kaplanNicePool_exists (D := κ) Z P b.property.1
  obtain ⟨A,wA,hwA,am,SCell,ACell,orbit,cs⟩ := kaplanHS_cellOrbit_of_split Z P basis tag (fun _ _ => Iff.rfl)
    hH kap rel unionSmall properSmall enumerate surj g fullZF pool fixed top hb hu hk checks hw
    eSmall empty coordinates uNonempty shrink vk vu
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
  have src : K7.Native.Source Z Pg X ω J := ⟨kap,rel,hz⟩
  have emptyTop := kapCondition_top Z kap rel hH eSmall empty
  have bEq : b.val = emptyD := Z.1.eq_of_same_members _ _ (fun x => iff_of_false
    (fun hx => empty x (((rel emptyD b.val).mp (top emptyD emptyTop.1)).2.2 x hx)) (empty x))
  have bEmpty : ∀ x, ¬ M.mem x b.val := bEq.symm ▸ empty
  have cells i : ∃ C₁ t₁, CheckedConditionName (M := M) Pg.B b.val X C₁ t₁ ∧
    (∀ x p, Entry_d M x p C₁ ↔ M.mem x X ∧ M.mem p Pg.B ∧ Entry_d M x i.val p) ∧ Pg.Value t₁ (SCell i).val := by
    obtain ⟨C₁,t₁,c₁,rd,v⟩ := cs i
    exact ⟨C₁,t₁,c₁,rd,v.2⟩
  obtain ⟨V,D,avg,nv,extra,avoid,all,read,amD⟩ := K7.Native.exactListByKaplan src tag basis (fun _ _ => Iff.rfl)
    hH idealSub unionSmall hb bEmpty hw hk hu coordinates vk.2 vu.2 orbit cells
    (classify Pg src b.val k u hb bEmpty hk hu) hwA wOrd am
  have meas : Measurable_d (kp_pair_l (ZF.modelsKP wz)) vκ :=
    ⟨ed_cardinal_l _ wz wOrd nv.ultra nv.nonprincipal nv.complete,
      wA,V,hwA,ωEq.symm ▸ hwκ',nv.ultra,nv.nonprincipal,nv.complete⟩
  exact ⟨Wmod,wz,vκ,wA,D,hwA,meas,amD,all⟩

#print axioms allAmorphous_from_Kaplan
end KM7

namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal LargeCardinal
open KY.Guarded Karagila7.Native
universe u
variable {M : Structure.{u}} {C : OrderedPairConvention}
variable (I : C.Interpretation M)

set_predicate AmorphousNative_d / amorphous_native_m (w A) in M using I :=
  ⟪¬ finite_sat_l(w,A) ∧ ∀ B, B ⊆ A → (finite_sat_l(w,B) ∨
    ∃ E, finite_sat_l(w,E) ∧ ∀ x ∈ A, x ∉ E → x ∈ B)⟫

set_predicate AllNormalAmorphous_d / all_normal_amorphous_m () in M using I :=
  ⟪∃ κ w A, Formula.satisfies_isOmega_iff(w) ∧ Measurable_d(κ) ∧
    amorphous_native_sat_l(w,A) ∧ (∀ μ, μ ∈ A ↔ nm_measure_sat_l(κ,μ))⟫

noncomputable def bountyAmorphous : Sentence :=
  Sentence.ofFormula (all_normal_amorphous_m (C := kpair_convention_l)) all_normal_amorphous_m_freeClosed
noncomputable def BountyAmorphousTheory : SetTheory.Theory := fun s => ZF s ∨ s = bountyAmorphous

theorem amorphousSentence_sat (Z : M.Models ZF) : M.SatisfiesSentence bountyAmorphous ↔
    ∃ κ w A, M.IsOmega w ∧ Measurable_d (kp_pair_l (ZF.modelsKP Z)) κ ∧
      K7.Amorphous Z w A ∧ (∀ μ, M.mem μ A ↔ Nm_measure_d κ μ) := by
  rw [bountyAmorphous,Structure.satisfiesSentence_iff]
  constructor
  · intro h
    obtain ⟨z⟩ := M.nonempty
    exact (all_normal_amorphous_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1
      ⟨Fin.elim0,fun _ => z⟩).mp (h (fun _ => z))
  · intro h f
    exact (all_normal_amorphous_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ⟨Fin.elim0,f⟩).mpr h

/-- Once the referenced exact Kaplan upper classification is supplied in a
prepared countable measurable ground, all other ingredients (including
fusion, actual HS modelhood and classification of its entire measure set)
are derived. No amorphousness or trace assumptions are inputs. -/
theorem consistency_amorphous_from_classified_ground (ZC : M.Models ZFC)
    (enumerate : Nat → M.Domain) (surj : Function.Surjective enumerate)
    {ω κ U : M.Domain} (hw : M.IsOmega ω) (ok : M.IsOrdinal κ) (hwκ : M.mem ω κ)
    (μ : Nm_measure_d κ U)
    (classify : let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))
      ∀ X J, (∀ α, M.mem α X ↔ M.mem α κ ∧ M.mem ω α ∧
        M.IsRegularCardinal I α ∧ M.IsStrongLimitCardinal I α) →
        (∀ a, M.mem a J ↔ KaplanSmall_d κ X a) → PreparedFloorClassification ZC X J ω κ U) :
    Consistent BountyAmorphousTheory := by
  obtain ⟨X,J,e,hX,hJ,large,he,eJ,unionSmall,properSmall,shrink⟩ := kaplanActualGround_exists ZC hw ok hwκ μ
  have fusion := fusionLawOfHead ZC hw ok hwκ μ hX hJ (kaplanHeadLaw_actual ZC hw ok hwκ μ hX hJ)
  obtain ⟨N,NZ,k,w,A,ww,nm,am,all⟩ := allAmorphous_from_Kaplan ZC enumerate surj hw ok hwκ
    (fun x hx => ((hX x).mp hx).1) ⟨κ,μ.ultra.1.2.1⟩ eJ he unionSmall properSmall shrink
    (fun D hD => ((hJ D).mp hD).1) (splitLawOfFusion ZC μ ok large fusion) (classify X J hX hJ)
  apply FirstOrderSemantics.consistent_l (M := N)
  refine ⟨NZ.1,fun s h => ?_⟩
  rcases h with h|rfl
  · exact NZ.2 s h
  · exact (amorphousSentence_sat NZ).mpr ⟨k,w,A,ww,nm,am,all⟩

#print axioms amorphousSentence_sat
#print axioms consistency_amorphous_from_classified_ground
end KM7
