import KM7CountableSupportDC
import KM7AmorphousFamilySupplement
import Karagila7Kaplan.KaplanHSFamily
import Karagila7Kaplan.MeasureAction
import Karagila7Kaplan.OrbitBarrier
import Karagila7Kaplan.Distinct

/-! Countable-support amorphous family of normal measures in an actual
ZF+DC symmetric model, including the cocountable-average measure.
The per-letter ambient split law in the prepared ground remains explicit.
Adapted from the credited original Karagila7Kaplan finite-support modules. -/

/-! Internal countability of small fragments of the measure orbit.
Use actual countable-sequence closure rather than an invalid inference
that countability always reflects to arbitrary symmetric submodels. -/
set_option autoImplicit false
namespace K7.Countable
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {W : Structure.{u}} {Ex : Structure.{v}} (WZ : W.Models ZF) (EZ : Ex.Models ZF)
local_alias "IW" => kp_pair_l (ZF.modelsKP WZ)
local_alias "IE" => kp_pair_l (ZF.modelsKP EZ)
variable (e : W.Domain → Ex.Domain) (ei : Function.Injective e)
variable (ef : ∀ a y, Ex.mem y (e a) ↔ ∃ b, W.mem b a ∧ e b = y)

include ei ef in
theorem countableReflect {w A : W.Domain} (ww : W.IsOmega w)
    (closure : ∀ X : W.Domain, ∀ f : Ex.Domain, Ex.IsSetFunctionFromTo IE f (e w) (e X) →
      ∃ v, e v = f)
    (small : Ex.CardinalLessOrEqual IE (e A) (e w)) :
    Small WZ w A := by
  classical
  have em {x a : W.Domain} := KP.kp_mem_image_l e ei ef (x := x) (a := a)
  have ee (i y f : W.Domain) := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP WZ)) EZ.1 i y f
  by_cases h : ∃ a, W.mem a A
  · obtain ⟨a,ha⟩ := h
    obtain ⟨inj,ij⟩ := small
    let w' := e w
    let A' := e A
    let a' := e a
    obtainₛ (point) f,ff,fr := ⟪n ∈ w' ↦ x ∈ A' |
      Entry_d(x,n,inj) ∨ (x = a' ∧ ¬ ∃ y ∈ A', Entry_d(y,n,inj))⟫ using IE
    case value =>
      intro n nn
      by_cases exi : ∃ y, Ex.mem y A' ∧ Entry_d Ex y n inj
      · obtain ⟨y,hy,yn⟩ := exi
        refine ⟨y,hy,.inl yn,?_⟩
        intro z hz
        rcases hz with zn | ⟨_,none⟩
        · exact ij.2 y z n yn zn
        · exact (none ⟨y,hy,yn⟩).elim
      · refine ⟨a',(em.mpr ha),.inr ⟨rfl,exi⟩,?_⟩
        intro z hz
        rcases hz with zn | ⟨eqz,_⟩
        · exact (exi ⟨z,ij.1.input_mem_of_pairMember zn,zn⟩).elim
        · exact eqz.symm
    have onto y (hy : Ex.mem y A') : ∃ i, Ex.mem i w' ∧ Entry_d Ex i y f := by
      obtain ⟨n,nn,yn⟩ := ij.1.2.2 y hy
      exact ⟨n,nn,(fr n y).mpr ⟨nn,Or.inl yn⟩⟩
    obtain ⟨g,eg⟩ := closure A f ff
    have fg : Ex.IsSetFunctionFromTo IE (e g) w' A' := eg.symm ▸ ff
    have gf : W.IsSetFunctionFromTo IW g w A := by
      refine ⟨⟨?_,?_⟩,?_,?_⟩
      · intro p hp
        obtain ⟨i,y,tag⟩ := fg.1.1 (e p) (em.mpr hp)
        have row : Entry_d Ex i y (e g) := ⟨e p,tag,em.mpr hp⟩
        obtain ⟨i',_,ie⟩ := (ef w i).mp (fg.input_mem_of_pairMember row)
        obtain ⟨y',_,ye⟩ := (ef A y).mp (fg.output_mem_of_pairMember row)
        exact ⟨i',y',(KP.kp_code_image_l (ZF.modelsKP WZ) (ZF.modelsKP EZ) e ei ef).mp (ie.symm ▸ ye.symm ▸ tag)⟩
      · intro i y z iy iz
        exact ei (fg.1.2 (e i) (e y) (e z) ((ee i y g).mp iy) ((ee i z g).mp iz))
      · intro i
        constructor
        · intro hi
          obtain ⟨y,hy,iy⟩ := fg.2.2 (e i) (em.mpr hi)
          obtain ⟨y',_,rfl⟩ := (ef A y).mp hy
          exact ⟨y',(ee i y' g).mpr iy⟩
        · rintro ⟨y,iy⟩
          exact em.mp (fg.input_mem_of_pairMember ((ee i y g).mp iy))
      · intro i hi
        obtain ⟨y,hy,iy⟩ := fg.2.2 (e i) (em.mpr hi)
        obtain ⟨y',hy',rfl⟩ := (ef A y).mp hy
        exact ⟨y',hy',(ee i y' g).mpr iy⟩
    have on : W.IsSetSurjectiveOnto IW g w A := by
      intro y hy
      obtain ⟨i,hi,iy⟩ := onto (e y) (em.mpr hy)
      obtain ⟨i',hi',rfl⟩ := (ef w i).mp hi
      exact ⟨i',hi',(ee i' y g).mpr (eg.symm ▸ iy)⟩
    obtainₛ id,idf := ⟪idₛ(w)⟫ using IW
    exact ZF.ordinal_image_bound_l IW WZ (ww.isOrdinal (ZF.modelsKP WZ)) ⟨id,idf.1⟩ gf on
  · exact ZF.finite_countable_l IW WZ ww (ZF.finite_empty_l IW WZ ww (fun a ha => h ⟨a,ha⟩))

#print axioms countableReflect
end K7.Countable

namespace K7.Countable
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {B R z : M.Domain} {G : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (gen : Generic_d M B R z G)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "Ex" => extension_l M Z B R z G
local_alias "EZ" => preserves_zf_l O Z gen
local_alias "IE" => kp_pair_l (ZF.modelsKP EZ)

include O gen in
theorem countableCaptured {W : Structure.{v}} (WZ : W.Models ZF)
    (e : W.Domain → Ex.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, Ex.mem y (e a) ↔ ∃ b, W.mem b a ∧ e b = y)
    {ω E : M.Domain} (hw : M.IsOmega ω) (small : Small Z ω E)
    {w A : W.Domain} (ww : W.IsOmega w)
    (closure : ∀ X : W.Domain, ∀ f : Ex.Domain, Ex.IsSetFunctionFromTo IE f (e w) (e X) →
      ∃ v, e v = f)
    (captured : ∀ a, W.mem a A → ∃ t, M.mem t E ∧ Qval_d M B R z G t (e a)) :
    Small WZ w A := by
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨j,jv,jf,ji⟩ := check_map_l O Z gen hb
  obtain ⟨Y,hY⟩ := ng_set_l O Z gen E
  have jω := image_omega_kp_l j ji jf Z (ZF.modelsKP EZ) hw
  have bound : Ex.CardinalLessOrEqual IE Y (j ω) :=
    ng_cardinal_bound_l O Z gen hb (hw.isOrdinal (ZF.modelsKP Z)) small hY j ji jf jv
  have sub : Ex.MemberSubset (e A) Y := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := (ef A x).mp hx
    obtain ⟨t,ht,hv⟩ := captured a ha
    exact (hY (e a)).mpr ⟨t,ht,hv⟩
  have ew := KP.kp_omega_image_eq_l (ZF.modelsKP WZ) (ZF.modelsKP EZ) e ei ef ww jω
  exact countableReflect WZ EZ e ei ef ww closure
    (ew.symm ▸ smallSubset EZ bound sub)

theorem countableNameRange {ω L S f E : M.Domain} (hw : M.IsOmega ω)
    (hf : M.IsSetFunctionFromTo I f L S) (small : Small Z ω E) :
    ∃ T, Small Z ω T ∧ ∀ t, M.mem t T ↔ ∃ i, M.mem i E ∧ Entry_d M i t f := by
  obtainₛ D,hD := ⟪i ∈ E | i ∈ L⟫
  obtainₛ g,hg := ⟪f ↾ D⟫ using I
  have gf := hg.isSetFunctionFromTo hf (fun i hi => ((hD i).mp hi).2)
  obtainₛ T,hT := ⟪ranₛ(g)⟫
  have fn : M.IsSetFunctionFromTo I g D T :=
    ⟨gf.1,gf.2.1,fun i hi => (gf.2.2 i hi).imp fun t h => ⟨(hT t).mpr ⟨i,h.2⟩,h.2⟩⟩
  have on : M.IsSetSurjectiveOnto I g D T := fun t ht =>
    ((hT t).mp ht).imp fun i it => ⟨gf.input_mem_of_pairMember it,it⟩
  refine ⟨T,ZF.ordinal_image_bound_l I Z (hw.isOrdinal (ZF.modelsKP Z))
    (smallSubset Z small (fun i hi => ((hD i).mp hi).1)) fn on,?_⟩
  intro t
  constructor
  · intro ht
    obtain ⟨i,it⟩ := (hT t).mp ht
    obtain ⟨di,fi⟩ := (hg.2 i t).mp it
    exact ⟨i,((hD i).mp di).1,fi⟩
  · rintro ⟨i,hi,it⟩
    exact (hT t).mpr ⟨i,(hg.2 i t).mpr ⟨(hD i).mpr ⟨hi,hf.input_mem_of_pairMember it⟩,it⟩⟩

include O gen in
theorem orbitCountableAmorphous {W : Structure.{v}} (WZ : W.Models ZF)
    (e : W.Domain → Ex.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, Ex.mem y (e a) ↔ ∃ b, W.mem b a ∧ e b = y)
    {ω L S f : M.Domain} (hw : M.IsOmega ω) (large : ¬ Small Z ω L)
    (dis : Distributive_d (M := M) B R z ω)
    (hf : M.IsSetFunctionFromTo I f L S)
    (hn : ∀ i t, Entry_d M i t f → Name_d M B t)
    {w A : W.Domain} (ww : W.IsOmega w)
    (closure : ∀ X : W.Domain, ∀ f : Ex.Domain, Ex.IsSetFunctionFromTo IE f (e w) (e X) →
      ∃ v, e v = f)
    (inside : ∀ i t y, Entry_d M i t f → Qval_d M B R z G t y → Ex.mem y (e A))
    (cover : ∀ a, W.mem a A → ∃ i t, Entry_d M i t f ∧ Qval_d M B R z G t (e a))
    (distinct : ∀ i j t s y, Entry_d M i t f → Entry_d M j s f →
      Qval_d M B R z G t y → Qval_d M B R z G s y → i = j)
    (homogeneous : ∀ C, W.MemberSubset C A → ∃ E, Small Z ω E ∧
      ∀ i j t s a c, Entry_d M i t f → Entry_d M j s f → ¬ M.mem i E → ¬ M.mem j E →
        Qval_d M B R z G t (e a) → Qval_d M B R z G s (e c) → (W.mem a C ↔ W.mem c C)) :
    Amorphous WZ w A := by
  classical
  refine ⟨?_,?_⟩
  · intro small
    obtain ⟨b,hb⟩ := gen.inhabited
    obtain ⟨j,jv,jf,ji⟩ := check_map_l O Z gen hb
    have jω := image_omega_kp_l j ji jf Z (ZF.modelsKP EZ) hw
    have ew := KP.kp_omega_image_eq_l (ZF.modelsKP WZ) (ZF.modelsKP EZ) e ei ef ww jω
    obtain ⟨k,hk⟩ := small
    have ek := image_injection_l (hEN := EZ.1) (hPN := KP.exists_pair (ZF.modelsKP EZ)) e ei ef hk
    have ka := K7.evaluatedInjection Z O gen hb hf hn j ji jf jv inside distinct
    obtain ⟨v,vv⟩ := ka
    exact large (distributive_countable_reflect_l O Z gen hw dis hb j ji jf jv
      (ew ▸ ZF.exists_compositionInjection EZ IE vv ek))
  · intro C sub
    obtain ⟨E,small,agree⟩ := homogeneous C sub
    obtain ⟨T,st,read⟩ := countableNameRange Z hw hf small
    by_cases hit : ∃ i t a, Entry_d M i t f ∧ ¬ M.mem i E ∧ Qval_d M B R z G t (e a) ∧ W.mem a C
    · obtain ⟨i,t,a,it,ni,va,ac⟩ := hit
      obtainₛ D,hD := ⟪x ∈ A | x ∉ C⟫
      have fd := countableCaptured Z O gen WZ e ei ef hw st ww closure (A := D) (fun x hx => by
        obtain ⟨xa,nc⟩ := (hD x).mp hx
        obtain ⟨j,s,js,vx⟩ := cover x xa
        have je : M.mem j E := Classical.byContradiction (fun nj => nc ((agree i j t s a x it js ni nj va vx).mp ac))
        exact ⟨s,(read s).mpr ⟨j,je,js⟩,vx⟩)
      exact .inr ⟨D,fd,fun x xa nd => Classical.byContradiction (fun nc => nd ((hD x).mpr ⟨xa,nc⟩))⟩
    · exact .inl (countableCaptured Z O gen WZ e ei ef hw st ww closure (A := C) (fun x xc => by
        obtain ⟨i,t,it,vx⟩ := cover x (sub x xc)
        have hi : M.mem i E := Classical.byContradiction (fun ni => hit ⟨i,t,x,it,ni,vx,xc⟩)
        exact ⟨t,(read t).mpr ⟨i,hi,it⟩,vx⟩))

#print axioms countableCaptured
#print axioms countableNameRange
#print axioms orbitCountableAmorphous
end K7.Countable


/-! Countable-support adaptations of the credited finite-support generator and transposition constructions. -/
set_option autoImplicit false
namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Model.Forcing.Internal KY.Guarded
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {H ω J : M.Domain}
theorem kaplanCountableHS_orbitName (P : KY.Order M)
    (basis : KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    (T : M.Domain) (hT : ∀ s, M.mem s T → Allowed (hsGuard kaplanCountableGuard) P s) :
    ∃ N t, OrbitSource (M := M) H T N ∧ Ng_name_d M P.B N t ∧
      Allowed (hsGuard kaplanCountableGuard) P t := by
  let group : GroundAutoGroup (M := M) P.B P.R P.z H :=
    ⟨basis.act,fun F G hF hG => basis.compose F hF G hG,basis.inverse⟩
  obtain ⟨N,t,hn,nt,_,hf⟩ := orbitName_exists Z group (T := T)
  obtain ⟨d⟩ := basis.inhabited
  refine ⟨N,t,hn,nt,hsBuild Z ((basis.read t nt.1).mpr ⟨d,fun F hF _ => hf F hF⟩) ?_⟩
  intro s p hsp
  obtain ⟨F,hF,v,hv,map⟩ := (hn s).mp ((nt.2 s p).mp hsp).1
  exact hsMap Z (basis.acts Z hF) (hT v hv) map

end Karagila7.Native



/-! The invariant ground set of HS nice names and the actual HS measure
name construction, with no external name selection. -/
set_option autoImplicit false

namespace Karagila7.Native

open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing.Internal
open KY.Guarded
universe u
variable {M : Structure.{u}} {H ω J : M.Domain}

structure KaplanCountableNicePool (P : KY.Order M) (b D W T : M.Domain) : Prop where
  nice : Ck_pool_d P.B b D W
  read : ∀ t, M.mem t T ↔ M.mem t W ∧ Allowed (hsGuard kaplanCountableGuard) P t

theorem kaplanCountableNicePool_exists (Z : M.Models ZF) (P : KY.Order M)
    {b D : M.Domain} (hb : M.mem b P.B) :
    ∃ W T, KaplanCountableNicePool (M := M) P b D W T := by
  obtain ⟨W,w⟩ := ck_pool_exists_l Z hb D
  let φ : UnarySchema 3 := { code := closedₛ[(hsGuard kaplanCountableGuard).closed] (hsGuard kaplanCountableGuard).body }
  let ρ : Env M 3 :=
    ⟨fun i => Fin.cases P.z (fun j => Fin.cases P.R (fun _ => P.B) j) i,fun _ => b⟩
  obtain ⟨T,rd⟩ := ZF.separation_exists_d Z φ ρ W
  have eq t : φ.denote ρ t ↔ Formula.satisfies
      (fenv_l (⟨Fin.elim0,fun _ => t⟩ : Env M 0) P.B P.R P.z t) (hsGuard kaplanCountableGuard).body := by
    simp only [φ, UnarySchema.read_open]
    apply Formula.closed_env_l _ (hsGuard kaplanCountableGuard).closed
    funext i
    exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun z => z.elim0) i) i) i) i
  refine ⟨W,T,w,fun t => (rd t).trans (and_congr_right (fun h => ?_))⟩
  exact (eq t).trans ((and_iff_right (w.name_l Z hb h)).symm)

theorem kaplanCountableNicePool_aut (Z : M.Models ZF) {P : KY.Order M}
    (basis : KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    {b D W T F s t : M.Domain} (pool : KaplanCountableNicePool (M := M) P b D W T)
    (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (hF : M.mem F H) (ns : Name_d M P.B s) (h : Nmap_d M F s t) : M.mem s T ↔ M.mem t T := by
  have forward (F s t : M.Domain) (hF : M.mem F H) (h : Nmap_d M F s t)
      (hs : M.mem s T) : M.mem t T := by
    obtain ⟨sw,allowed⟩ := (pool.read s).mp hs
    exact (pool.read t).mpr ⟨pool.nice.aut_image_l Z (basis.act F hF) (fixB F hF) sw h,
      hsMap Z (basis.acts Z hF) allowed h⟩
  refine ⟨forward F s t hF h,fun ht => ?_⟩
  obtain ⟨F',hF',inv⟩ := basis.inverse F hF
  exact forward F' t s hF' (aut_nmap_inverse_l Z (basis.act F hF) inv ns h) ht

/-- A single measure name generated from its HS exact cell and the checked
ground filter is hereditarily symmetric. -/
theorem kaplanCountableHS_generatorName (Z : M.Models ZF) {P : KY.Order M}
    (basis : KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    {b D W T S U u : M.Domain} (pool : KaplanCountableNicePool (M := M) P b D W T)
    (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (hb : M.mem b P.B) (hU : Check_d M b U u)
    (hS : Allowed (hsGuard kaplanCountableGuard) P S) :
    ∃ t, GeneratorName (M := M) P.B P.R P.z u S T t ∧ Allowed (hsGuard kaplanCountableGuard) P t := by
  have nT : ∀ s, M.mem s T → Name_d M P.B s := fun s hs => ((pool.read s).mp hs).2.1
  obtain ⟨t,ht⟩ := generatorName_exists (R := P.R) (z := P.z) (U := u) (S := S) Z nT
  obtain ⟨d,hd⟩ := (basis.read S hS.1).mp (hsRoot Z hS)
  have allowed : Allowed kaplanCountableGuard P t := (basis.read t ht.name).mpr ⟨d,fun F hF k =>
    generatorName_aut Z (basis.act F hF) (check_name_l M (check_range_l M Z) hb hU)
      hS.1 (aut_check_fixed_l Z (basis.act F hF) (fixB F hF) hU) (hd F hF k)
      nT (fun _ _ ns h => kaplanCountableNicePool_aut Z basis pool fixB hF ns h) ht ht⟩
  refine ⟨t,ht,hsBuild Z allowed ?_⟩
  intro s p hs
  exact ((pool.read s).mp ((ht.entries s p).mp hs).1).2

end Karagila7.Native


set_option autoImplicit false

namespace Karagila7.Native

open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing.Internal
open KY.Guarded
universe u
variable {M : Structure.{u}} {H ω J X L : M.Domain}

/-- When the ground filter can delete the exceptional coordinate set K,
the actual permuted measure name is forced equal to its indexed target.
The two exact cell names need not be forced equal. -/
theorem kaplanCountableGenerator_equivariance (Z : M.Models ZF) {P : KY.Order M}
    (basis : KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    (enumerate : Nat → M.Domain) (surj : Function.Surjective enumerate)
    {b D W T F A C Cj Si Sj U u ti tj i j K : M.Domain}
    (pool : KaplanCountableNicePool (M := M) P b D W T)
    (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (top : ∀ p, M.mem p P.B → Entry_d M p b P.R)
    (hF : M.mem F H) (perm : CoordPerm (M := M) X L A)
    (action : CoordActionCode_d (M := M) P.B A F)
    (hj : ∀ x, M.mem x X → ¬ M.mem x K → CoordValue_d (M := M) A x i j)
    (shrink : ∀ Y, M.mem Y U → ∃ Y', M.mem Y' U ∧
      ∀ x, M.mem x Y' → M.mem x Y ∧ ¬ M.mem x K)
    (hU : Check_d M b U u)
    (SiName : CheckedConditionName (M := M) P.B b X C Si)
    (SjName : CheckedConditionName (M := M) P.B b X Cj Sj)
    (readi : ∀ x p, Entry_d M x p C ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i p)
    (readj : ∀ x p, Entry_d M x p Cj ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x j p)
    (ni : GeneratorName (M := M) P.B P.R P.z u Si T ti)
    (nj : GeneratorName (M := M) P.B P.R P.z u Sj T tj) :
    ∃ ti', Nmap_d M F ti ti' ∧ ∀ p, M.mem p P.B → p ≠ P.z →
      Eq_force_d M P.B P.R P.z p ti' tj := by
  let aut := basis.act F hF
  let fix := fixB F hF
  have hb := (aut.domain b b fix).1
  obtain ⟨C',Si',nSi',image,rd⟩ := cellName_image Z aut fix SiName
  have nT : ∀ t, M.mem t T → Name_d M P.B t := fun t h => ((pool.read t).mp h).2.1
  obtain ⟨ti', nti'⟩ := generatorName_exists (R := P.R) (z := P.z) (U := u) (S := Si') Z nT
  have map := generatorName_aut Z aut (check_name_l M (check_range_l M Z) hb hU) SiName.name
    (aut_check_fixed_l Z aut fix hU) image nT
    (fun _ _ ns h => kaplanCountableNicePool_aut Z basis pool fixB hF ns h) ni nti'
  refine ⟨ti',map,fun p hp hz => generatorName_eq_force_mod_null Z P.laws enumerate surj nti' nj hp hz ?_⟩
  intro G gen _
  obtain ⟨q,hq⟩ := gen.inhabited
  have hbG := gen.upward q b hq hb (top q (gen.proper q hq).1)
  obtain ⟨e,he,hMem,hinj⟩ := check_map_l P.laws Z gen hbG
  obtain ⟨s,hs⟩ := name_value_l (R := P.R) (z := P.z) (U := G) nSi'.name
  obtain ⟨s',hs'⟩ := name_value_l (R := P.R) (z := P.z) (U := G) SjName.name
  refine ⟨e U,s,s',e K,he U u hU,hs,hs',?_,?_⟩
  · intro Y hY
    obtain ⟨Y₀,hY₀,rfl⟩ := (hMem U Y).mp hY
    obtain ⟨V,hV,hshrink⟩ := shrink Y₀ hY₀
    refine ⟨e V,(hMem U (e V)).mpr ⟨V,hV,rfl⟩,fun x hx => ?_⟩
    obtain ⟨x₀,hx₀,rfl⟩ := (hMem V x).mp hx
    refine ⟨(hMem Y₀ (e x₀)).mpr ⟨x₀,(hshrink x₀ hx₀).1,rfl⟩,fun hxK => ?_⟩
    obtain ⟨x',hx',xe⟩ := (hMem K (e x₀)).mp hxK
    exact (hshrink x₀ hx₀).2 (hinj xe ▸ hx')
  · exact checkedCellValues_agree_off Z P.laws gen hb nSi' SjName e he hs hs'
      (fun d hd => (hMem K (e d)).mpr ⟨d,hd,rfl⟩) (fun x q hx hq hxK => by
        have hqB := (gen.proper q hq).1
        refine ⟨?_,?_⟩
        · intro h
          obtain ⟨_,p,hpq,hpc⟩ := (rd x q).mp h
          have img := ((action.2 p q).mp hpq).2.2
          exact (readj x q).mpr ⟨hx,hqB,(img x j).mpr ⟨i,((readi x p).mp hpc).2.2,hj x hx hxK⟩⟩
        · intro h
          obtain ⟨p,hpq⟩ := aut.onto q hqB
          have e := (action.2 p q).mp hpq
          obtain ⟨a,ha,aj⟩ := (e.2.2 x j).mp ((readj x q).mp h).2.2
          exact (rd x q).mpr ⟨hx,p,hpq,(readi x p).mpr ⟨hx,e.1,
            perm.injective x a i j aj (hj x hx hxK) ▸ ha⟩⟩)

end Karagila7.Native


set_option autoImplicit false

namespace Karagila7.Native

open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing.Internal
open KY.Guarded
universe u
variable {M : Structure.{u}}
variable (Z : M.Models ZF)
local_alias "I" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP Z))
include Z
variable {X L J H ω : M.Domain}

private def countableMemTestEnv (x s : M.Domain) : Env M 2 :=
  ⟨fun i => Fin.cases s (fun _ => x) i, fun _ => s⟩

/-- At every condition in the given actual generic, there is an internally
coded, support-preserving automorphism which interchanges both displayed
measure names up to forced equality. -/
theorem kaplanCountableOrbit_outside_swap (P : KY.Order M)
    (basis : KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    (level : ∀ d F, basis.level d F ↔
      CoordSupportLevel (M := M) X L J P.B d.labels d.coords F)
    (hH : ∀ F, M.mem F H ↔ GroupGraphCode_d (M := M) X L J P.B F)
    (kap : ∀ p, M.mem p P.B ↔ KapCondition_d I X L J p)
    (rel : ∀ p q, Entry_d M p q P.R ↔ M.mem p P.B ∧ M.mem q P.B ∧ M.MemberSubset q p)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (enumerate : Nat → M.Domain) (surj : Function.Surjective enumerate)
    {G : M.Domain → Prop} (gen : Generic_d M P.B P.R P.z G)
    {b D W T U u m d₁ d₂ : M.Domain}
    (pool : KaplanCountableNicePool (M := M) P b D W T)
    (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (top : ∀ p, M.mem p P.B → Entry_d M p b P.R)
    (hU : Check_d M b U u)
    (shrink : ∀ K, M.mem K J → ∀ Y, M.mem Y U → ∃ Y', M.mem Y' U ∧
      ∀ x, M.mem x Y' → M.mem x Y ∧ ¬ M.mem x K)
    (d : KaplanCountableSupport Z ω J) (support : ∀ F, M.mem F H → basis.level d F → Nmap_d M F m m)
    {i j : M.Domain} (hi : M.mem i L) (hj : M.mem j L)
    (ni : ¬ M.mem i d.labels) (nj : ¬ M.mem j d.labels) (ne : i ≠ j)
    (cells : ∀ k : M.Domain, M.mem k L →
      ∃ C S t, CheckedConditionName (M := M) P.B b X C S ∧
        (∀ x p, Entry_d M x p C ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x k p) ∧
        GeneratorName (M := M) P.B P.R P.z u S T t ∧
        (k = i → t = d₁) ∧ (k = j → t = d₂))
    (p : M.Domain) (hp : G p) :
    ∃ F ti' tj', Aut_d M P.B P.R P.z F ∧ Entry_d M p p F ∧ Nmap_d M F m m ∧
      Nmap_d M F d₁ ti' ∧ Nmap_d M F d₂ tj' ∧
      Eq_force_d M P.B P.R P.z p ti' d₂ ∧ Eq_force_d M P.B P.R P.z p tj' d₁ := by
  obtain ⟨Ci,Si,ti,hiCell,ri,mi,eti,_⟩ := cells i hi
  obtain ⟨Cj,Sj,tj,hjCell,rj,mj,_,etj⟩ := cells j hj
  have iti : ti = d₁ := eti rfl
  have jtj : tj = d₂ := etj rfl
  subst d₁ d₂
  obtain ⟨E,A,F,hF,_,fix,read,action,hE,perm,ev⟩ :=
    chosen_transposition_coded Z hH kap rel unionSmall d.small hi hj ne (gen.proper p hp).1
  obtainₛ K,hK := ⟪d.coords ∪ E⟫
  have hsK := unionSmall d.coords E K d.small hE hK
  have offI (x : M.Domain) (hx : M.mem x X) (hxK : ¬ M.mem x K) :
      CoordValue_d (M := M) A x i j :=
    (read x i j).mpr ⟨hx,hi,hj,Or.inr ⟨⟨fun h => hxK ((hK x).mpr (Or.inl h)),
      fun h => hxK ((hK x).mpr (Or.inr h))⟩,Or.inl ⟨rfl,rfl⟩⟩⟩
  have offJ (x : M.Domain) (hx : M.mem x X) (hxK : ¬ M.mem x K) :
      CoordValue_d (M := M) A x j i :=
    (read x j i).mpr ⟨hx,hj,hi,Or.inr ⟨⟨fun h => hxK ((hK x).mpr (Or.inl h)),
      fun h => hxK ((hK x).mpr (Or.inr h))⟩,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩⟩
  have hFix : FixesCoordinates (M := M) X A d.labels d.coords := by
    refine ⟨?_,?_⟩
    · intro x a b hx h
      rcases ((read x a b).mp h).2.2.2 with ⟨_,r⟩ | ⟨⟨n,_⟩,_⟩
      · exact r
      · exact (n hx).elim
    · intro x a b _ ha h
      rcases ((read x a b).mp h).2.2.2 with ⟨_,r⟩ | ⟨_,⟨r,_⟩|⟨r,_⟩|⟨_,_,r⟩⟩
      · exact r
      · exact (ni (r ▸ ha)).elim
      · exact (nj (r ▸ ha)).elim
      · exact r
  have l : basis.level d F := (level d F).mpr ⟨A,perm,ev,action,hFix⟩
  have pProper := gen.proper p hp
  obtain ⟨ti',mapI,eqI⟩ := kaplanCountableGenerator_equivariance Z basis enumerate surj pool fixB
    top hF perm action offI (shrink K hsK) hU hiCell hjCell ri rj mi mj
  obtain ⟨tj',mapJ,eqJ⟩ := kaplanCountableGenerator_equivariance Z basis enumerate surj pool fixB
    top hF perm action offJ (shrink K hsK) hU hjCell hiCell rj ri mj mi
  exact ⟨F,ti',tj',basis.act F hF,fix,support F hF l,mapI,mapJ,
    eqI p pProper.1 pProper.2,eqJ p pProper.1 pProper.2⟩

/-- All indexed orbit members outside the support of a subset agree about
membership. The transposition is constructed at the common deciding
condition, and all equivalences used after it are forced in the same
generic. -/
theorem kaplanCountableOrbit_agrees_outside (P : KY.Order M)
    (basis : KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    (level : ∀ d F, basis.level d F ↔
      CoordSupportLevel (M := M) X L J P.B d.labels d.coords F)
    (hH : ∀ F, M.mem F H ↔ GroupGraphCode_d (M := M) X L J P.B F)
    (kap : ∀ p, M.mem p P.B ↔ KapCondition_d I X L J p)
    (rel : ∀ p q, Entry_d M p q P.R ↔ M.mem p P.B ∧ M.mem q P.B ∧ M.MemberSubset q p)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (enumerate : Nat → M.Domain) (surj : Function.Surjective enumerate)
    {G : M.Domain → Prop} (gen : Generic_d M P.B P.R P.z G)
    {b D W T U u m d₁ d₂ : M.Domain}
    (pool : KaplanCountableNicePool (M := M) P b D W T)
    (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (top : ∀ p, M.mem p P.B → Entry_d M p b P.R)
    (hU : Check_d M b U u)
    (shrink : ∀ K, M.mem K J → ∀ Y, M.mem Y U → ∃ Y', M.mem Y' U ∧
      ∀ x, M.mem x Y' → M.mem x Y ∧ ¬ M.mem x K)
    (d : KaplanCountableSupport Z ω J) (support : ∀ F, M.mem F H → basis.level d F → Nmap_d M F m m)
    {i j : M.Domain} (hi : M.mem i L) (hj : M.mem j L)
    (ni : ¬ M.mem i d.labels) (nj : ¬ M.mem j d.labels) (ne : i ≠ j)
    (cells : ∀ k : M.Domain, M.mem k L →
      ∃ C S t, CheckedConditionName (M := M) P.B b X C S ∧
        (∀ x p, Entry_d M x p C ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x k p) ∧
        GeneratorName (M := M) P.B P.R P.z u S T t ∧
        (k = i → t = d₁) ∧ (k = j → t = d₂))
    {s x y : (extension_l M Z P.B P.R P.z G).Domain}
    (vm : Qval_d M P.B P.R P.z G m s) (vi : Qval_d M P.B P.R P.z G d₁ x)
    (vj : Qval_d M P.B P.R P.z G d₂ y) :
    x ∈ s ↔ y ∈ s := by
  obtain ⟨Ci,Si,ti,hiCell,ri,mi,eti,_⟩ := cells i hi
  obtain ⟨Cj,Sj,tj,hjCell,rj,mj,_,etj⟩ := cells j hj
  have iti : ti = d₁ := eti rfl
  have jtj : tj = d₂ := etj rfl
  subst d₁ d₂
  have swappable := kaplanCountableOrbit_outside_swap Z P basis level hH kap rel unionSmall enumerate surj gen
    pool fixB top hU shrink d support hi hj ni nj ne (d₁ := ti) (d₂ := tj) cells
  let φ : Formula 1 2 := .mem (.bound 1) .newest
  have hc : φ.FreeClosed := ⟨rfl,rfl⟩
  have avoid {x' y' : (extension_l M Z P.B P.R P.z G).Domain} {ti' tj' : M.Domain}
      (vx : Qval_d M P.B P.R P.z G ti' x') (vy : Qval_d M P.B P.R P.z G tj' y')
      (swap : ∀ p, G p → ∃ F v, Aut_d M P.B P.R P.z F ∧ Entry_d M p p F ∧
        Nmap_d M F m m ∧ Nmap_d M F ti' v ∧ Eq_force_d M P.B P.R P.z p v tj')
      (hyes : x' ∈ s) (hno : y' ∉ s) : False := by
    apply no_opposite_in_generic Z P.laws gen φ hc (countableMemTestEnv ti' m) (countableMemTestEnv tj' m)
      (countableMemTestEnv x' s) (countableMemTestEnv y' s)
      (fun i => Fin.cases vm (fun _ => vx) i) (fun i => Fin.cases vm (fun _ => vy) i) ?_ hyes hno
    intro p hp
    obtain ⟨F,v,aut,fix,mm,map,eq⟩ := swap p hp
    exact ⟨F,countableMemTestEnv v m,aut,fix,fun i => Fin.cases mm (fun _ => map) i,
      fun i => Fin.cases (eq_force_refl_l P.laws Z (gen.proper p hp).1 (qval_name_l vm)) (fun _ => eq) i⟩
  constructor
  · intro h
    exact Classical.byContradiction (fun no => avoid vi vj (fun p hp => by
      obtain ⟨F,a,b',au,f,mm,im,_,he,_⟩ := swappable p hp
      exact ⟨F,a,au,f,mm,im,he⟩) h no)
  · intro h
    exact Classical.byContradiction (fun no => avoid vj vi (fun p hp => by
      obtain ⟨F,a,b',au,f,mm,_,jm,_,he⟩ := swappable p hp
      exact ⟨F,b',au,f,mm,jm,he⟩) h no)


private def countableRelTestEnv (x y s : M.Domain) : Env M 3 :=
  ⟨fun i => Fin.cases s (fun j => Fin.cases y (fun _ => x) j) i, fun _ => s⟩

/-- The same transposition rules out a strict orientation, without needing
the smallness of the actual orbit of the finite support. -/
theorem kaplanCountableOrbit_relation_symmetric (P : KY.Order M)
    (basis : KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    (level : ∀ d F, basis.level d F ↔
      CoordSupportLevel (M := M) X L J P.B d.labels d.coords F)
    (hH : ∀ F, M.mem F H ↔ GroupGraphCode_d (M := M) X L J P.B F)
    (kap : ∀ p, M.mem p P.B ↔ KapCondition_d I X L J p)
    (rel : ∀ p q, Entry_d M p q P.R ↔ M.mem p P.B ∧ M.mem q P.B ∧ M.MemberSubset q p)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J)
    (enumerate : Nat → M.Domain) (surj : Function.Surjective enumerate)
    {G : M.Domain → Prop} (gen : Generic_d M P.B P.R P.z G)
    {b D W T U u m d₁ d₂ : M.Domain}
    (pool : KaplanCountableNicePool (M := M) P b D W T)
    (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (top : ∀ p, M.mem p P.B → Entry_d M p b P.R)
    (hU : Check_d M b U u)
    (shrink : ∀ K, M.mem K J → ∀ Y, M.mem Y U → ∃ Y', M.mem Y' U ∧
      ∀ x, M.mem x Y' → M.mem x Y ∧ ¬ M.mem x K)
    (d : KaplanCountableSupport Z ω J) (support : ∀ F, M.mem F H → basis.level d F → Nmap_d M F m m)
    {i j : M.Domain} (hi : M.mem i L) (hj : M.mem j L)
    (ni : ¬ M.mem i d.labels) (nj : ¬ M.mem j d.labels) (ne : i ≠ j)
    (cells : ∀ k : M.Domain, M.mem k L →
      ∃ C S t, CheckedConditionName (M := M) P.B b X C S ∧
        (∀ x p, Entry_d M x p C ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x k p) ∧
        GeneratorName (M := M) P.B P.R P.z u S T t ∧
        (k = i → t = d₁) ∧ (k = j → t = d₂))
    {s x y : (extension_l M Z P.B P.R P.z G).Domain}
    (vm : Qval_d M P.B P.R P.z G m s) (vi : Qval_d M P.B P.R P.z G d₁ x)
    (vj : Qval_d M P.B P.R P.z G d₂ y) :
    Entry_d (extension_l M Z P.B P.R P.z G) x y s ↔
      Entry_d (extension_l M Z P.B P.R P.z G) y x s := by
  let φ : Formula 1 3 := entry_m (.bound 2) (.bound 1) .newest
  have hc : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  have eE := extension_ext_l P.laws Z gen
  have swappable := kaplanCountableOrbit_outside_swap Z P basis level hH kap rel unionSmall enumerate surj gen
    pool fixB top hU shrink d support hi hj ni nj ne cells
  have avoid {x' y' : (extension_l M Z P.B P.R P.z G).Domain} {ti' tj' : M.Domain}
      (vx : Qval_d M P.B P.R P.z G ti' x') (vy : Qval_d M P.B P.R P.z G tj' y')
      (swap : ∀ p, G p → ∃ F v w, Aut_d M P.B P.R P.z F ∧ Entry_d M p p F ∧
        Nmap_d M F m m ∧ Nmap_d M F ti' v ∧ Nmap_d M F tj' w ∧
        Eq_force_d M P.B P.R P.z p v tj' ∧ Eq_force_d M P.B P.R P.z p w ti')
      (hyes : Entry_d (extension_l M Z P.B P.R P.z G) x' y' s)
      (hno : ¬ Entry_d (extension_l M Z P.B P.R P.z G) y' x' s) : False := by
    let Ex := extension_l M Z P.B P.R P.z G
    have truth' (v w : Ex.Domain) :
        Formula.satisfies (countableRelTestEnv v w s) φ ↔ Entry_d Ex v w s :=
      entry_sat_l Ex eE (countableRelTestEnv v w s) (.bound 2) (.bound 1) .newest
    apply no_opposite_in_generic Z P.laws gen φ hc (countableRelTestEnv ti' tj' m) (countableRelTestEnv tj' ti' m)
      (countableRelTestEnv x' y' s) (countableRelTestEnv y' x' s)
      (fun i => Fin.cases vm (fun j => Fin.cases vy (fun _ => vx) j) i)
      (fun i => Fin.cases vm (fun j => Fin.cases vx (fun _ => vy) j) i) ?_
      ((truth' x' y').mpr hyes) (fun h => hno ((truth' y' x').mp h))
    intro p hp
    obtain ⟨F,v,w,au,fix,mm,mv,mw,ev,ew⟩ := swap p hp
    have self := eq_force_refl_l P.laws Z (gen.proper p hp).1 (qval_name_l vm)
    exact ⟨F,countableRelTestEnv v w m,au,fix,fun i => Fin.cases mm (fun j => Fin.cases mw (fun _ => mv) j) i,
      fun i => Fin.cases self (fun j => Fin.cases ew (fun _ => ev) j) i⟩
  constructor
  · intro yes
    exact Classical.byContradiction (fun no => avoid vi vj swappable yes no)
  · intro yes
    exact Classical.byContradiction (fun no => avoid vj vi (fun p hp => by
      obtain ⟨F,v,w,au,fix,mm,mv,mw,ev,ew⟩ := swappable p hp
      exact ⟨F,w,v,au,fix,mm,mw,mv,ew,ev⟩) yes no)

end Karagila7.Native


set_option autoImplicit false

namespace Karagila7.Native

open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing.Internal
open KY.Guarded
universe u
variable {M : Structure.{u}}
variable (Z : M.Models ZF)
local_alias "I" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP Z))
include Z
variable {X L J H ω : M.Domain}

/-- The same ground function records all the labels, and the full orbit of
its range gives a single genuine hereditary symmetric parent name. -/
theorem kaplanCountableHS_labelFamily (P : KY.Order M)
    (basis : KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    (tag : KapGuardTag_d (M := M) P.z P.B X L J H ω)
    {b D W T U u : M.Domain} (pool : KaplanCountableNicePool (M := M) P b D W T)
    (rel : ∀ p q, Entry_d M p q P.R ↔ M.mem p P.B ∧ M.mem q P.B ∧ M.MemberSubset q p)
    (top : ∀ p, M.mem p P.B → Entry_d M p b P.R)
    (fixB : ∀ F, M.mem F H → Entry_d M b b F) (hb : M.mem b P.B) (hbz : b ≠ P.z)
    (hU : Check_d M b U u)
    (hw : M.IsOmega ω) {e : M.Domain} (eJ : M.mem e J) (empty : ∀ x, ¬ M.mem x e) :
    ∃ S f N t, M.IsSetFunctionFromTo I f L S ∧
      (∀ i v, Entry_d M i v f ↔ M.mem i L ∧ LabelNameCode_d (M := M) P.B P.R P.z b X u T i v) ∧
      (∀ v, M.mem v S ↔ ∃ i, M.mem i L ∧ LabelNameCode_d (M := M) P.B P.R P.z b X u T i v) ∧
      (∀ i v, Entry_d M i v f → ∃ C a, CheckedConditionName (M := M) P.B b X C a ∧
        (∀ x p, Entry_d M x p C ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i p) ∧
        Allowed (hsGuard kaplanCountableGuard) P a ∧ GeneratorName (M := M) P.B P.R P.z u a T v ∧
        Allowed (hsGuard kaplanCountableGuard) P v) ∧
      OrbitSource (M := M) H S N ∧ Ng_name_d M P.B N t ∧ Allowed (hsGuard kaplanCountableGuard) P t := by
  have nT v (hv : M.mem v T) := ((pool.read v).mp hv).2.1
  obtain ⟨S,f,hf,rf,rS⟩ := labelNameFamily_exists (R := P.R) (z := P.z) (X := X) (U := u) Z L hb nT
  have make i v (hiv : Entry_d M i v f) : ∃ C a, CheckedConditionName (M := M) P.B b X C a ∧
        (∀ x p, Entry_d M x p C ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i p) ∧
        Allowed (hsGuard kaplanCountableGuard) P a ∧ GeneratorName (M := M) P.B P.R P.z u a T v ∧
        Allowed (hsGuard kaplanCountableGuard) P v := by
    obtain ⟨hi,code⟩ := (rf i v).mp hiv
    obtain ⟨C,a,cell,rd⟩ := nativeCell_exists Z X P.B i hb
    obtain ⟨b₀,top₀,checks⟩ := (basis.system Z).checks Z
    have eb₀ : b₀.val = b := Z.1.eq_of_same_members _ _ (fun x =>
      ⟨((rel b b₀.val).mp (top₀ ⟨b,hb,hbz⟩)).2.2 x,
       ((rel b₀.val b).mp (top b₀.val b₀.property.1)).2.2 x⟩)
    have checkHS (x s : M.Domain) (h : Check_d M b x s) : Allowed (hsGuard kaplanCountableGuard) P s :=
      checks x s (eb₀.symm ▸ h)
    obtainₛ E, hE := ⟪{i}⟫
    have finE : Finite_d I ω E := by
      apply ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw empty)
      intro x
      exact (hE x).trans ⟨Or.inr,fun h => h.elim (fun hx => (empty x hx).elim) id⟩
    have ha := (kaplanCountableGuard_read Z P tag cell.name).mpr ⟨⟨E,e,ZF.finite_countable_l I Z hw finE,eJ⟩,fun F hF lev =>
      nativeCell_support Z ((hE i).mpr rfl) hi lev (basis.act F hF) (fixB F hF) cell rd⟩
    have hs := hsBuild Z ha (fun s p hsp => by
      obtain ⟨_,d,_,hcheck,_⟩ := (cell.entries s p).mp hsp
      exact checkHS d s hcheck)
    obtain ⟨v',name,hv'⟩ := kaplanCountableHS_generatorName Z basis pool fixB hb hU hs
    have eQ := labelNameCode_unique Z (labelNameCode_of cell rd name) code
    exact ⟨C,a,cell,rd,hs,eQ ▸ name,eQ ▸ hv'⟩
  have all v (hv : M.mem v S) : Allowed (hsGuard kaplanCountableGuard) P v := by
    obtain ⟨i,hi,h⟩ := (rS v).mp hv
    obtain ⟨_,_,_,_,_,_,hv'⟩ := make i v ((rf i v).mpr ⟨hi,h⟩)
    exact hv'
  obtain ⟨N,t,hN,nt,hs⟩ := kaplanCountableHS_orbitName Z P basis S all
  exact ⟨S,f,N,t,hf,rf,rS,make,hN,nt,hs⟩

end Karagila7.Native

namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing.Internal LargeCardinal InnerModel
open KY.Guarded
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {X L J H ω : M.Domain}
include Z
theorem kaplanCountableHS_amorphousOrbit (P : KY.Order M)
    (basis : KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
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
    {b D W T U u S f N t : M.Domain} (pool : KaplanCountableNicePool (M := M) P b D W T)
    (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (top : ∀ p, M.mem p P.B → Entry_d M p b P.R)
    (hU : Check_d M b U u) (hw : M.IsOmega ω)
    (shrink : ∀ K, M.mem K J → ∀ Y, M.mem Y U → ∃ Y', M.mem Y' U ∧
      ∀ x, M.mem x Y' → M.mem x Y ∧ ¬ M.mem x K)
    (hf : M.IsSetFunctionFromTo I f L S)
    (large : ¬ K7.Countable.Small Z ω L)
    (dis : Distributive_d (M := M) P.B P.R P.z ω)
    (closure : ∀ w : (model (basis.pool Z) G).Domain, (model (basis.pool Z) G).IsOmega w →
      ∀ X : (model (basis.pool Z) G).Domain, ∀ f : (extension_l M Z P.B P.R P.z G).Domain,
      (extension_l M Z P.B P.R P.z G).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (preserves_zf_l P.laws Z gen))) f w.val X.val →
      ∃ v : (model (basis.pool Z) G).Domain, v.val = f)
    (on : ∀ v, M.mem v S → ∃ i, Entry_d M i v f)
    (cells : ∀ i v, Entry_d M i v f → ∃ C a, CheckedConditionName (M := M) P.B b X C a ∧
        (∀ x p, Entry_d M x p C ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i p) ∧
        Allowed (hsGuard kaplanCountableGuard) P a ∧ GeneratorName (M := M) P.B P.R P.z u a T v ∧
        Allowed (hsGuard kaplanCountableGuard) P v)
    (orbit : OrbitSource (M := M) H S N) (tn : Ng_name_d M P.B N t)
    (ht : Allowed (hsGuard kaplanCountableGuard) P t)
    (distinct : ∀ i j v w (μ ν : (model (basis.pool Z) G).Domain), M.mem i L → M.mem j L → i ≠ j →
      Entry_d M i v f → Entry_d M j w f → value (basis.pool Z) v μ → value (basis.pool Z) w ν → μ ≠ ν) :
    ∃ A : (model (basis.pool Z) G).Domain, value (basis.pool Z) t A ∧
      (∀ a : (model (basis.pool Z) G).Domain, (model (basis.pool Z) G).mem a A ↔
        ∃ i v, Entry_d M i v f ∧ Qval_d M P.B P.R P.z G v a.val) ∧
      ∃ w, (model (basis.pool Z) G).IsOmega w ∧ K7.Countable.Amorphous (basis.zf Z gen) w A := by
  classical
  let Wmod := model (basis.pool Z) G
  let Ex := extension_l M Z P.B P.R P.z G
  have wz := basis.zf Z gen
  let e : Wmod.Domain → Ex.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef (a : Wmod.Domain) (y : Ex.Domain) : Ex.mem y (e a) ↔ ∃ c, Wmod.mem c a ∧ e c = y := by
    constructor
    · intro hy
      obtain ⟨c,eq⟩ := transitive (basis.pool Z) Z gen a hy
      exact ⟨c,by change c.val ∈ a.val; rw [eq]; exact hy,eq⟩
    · rintro ⟨c,h,rfl⟩; exact h
  obtain ⟨A,va⟩ := valExists (G := G) (basis.pool Z) ht
  obtain ⟨w,ww⟩ := ZF.exists_omega wz
  have allowed i v (iv : Entry_d M i v f) : Allowed (hsGuard kaplanCountableGuard) P v := by
    obtain ⟨_,_,_,_,_,_,h⟩ := cells i v iv
    exact h
  have total i (hi : M.mem i L) : ∃ v, Entry_d M i v f :=
    (hf.2.2 i hi).elim fun v h => ⟨v,h.2⟩
  have inside i v y (iv : Entry_d M i v f) (vy : Qval_d M P.B P.R P.z G v y) : Ex.mem y (e A) := by
    obtain ⟨F,hF,id⟩ := basis.ident
    have hv : M.mem v S := hf.output_mem_of_pairMember iv
    exact (ng_value_l P.laws Z gen tn va.2 y).mpr ⟨v,(orbit v).mpr ⟨F,hF,v,hv,nmap_identity_l Z id (allowed i v iv).1⟩,vy⟩
  have cover a (ha : Wmod.mem a A) : ∃ i v, Entry_d M i v f ∧ Qval_d M P.B P.R P.z G v (e a) := by
    obtain ⟨s,hs,vs⟩ := (ng_value_l P.laws Z gen tn va.2 (e a)).mp ha
    obtain ⟨F,hF,v,hv,map⟩ := (orbit s).mp hs
    obtain ⟨i,iv⟩ := on v hv
    obtain ⟨C,Si,ci,ri,_,ngi,_⟩ := cells i v iv
    obtain ⟨L,pc,ev,act⟩ := (hH F).mp hF
    have perm := coordPermCode_iff.mp pc
    obtain ⟨K,hK,eq⟩ := ev
    obtain ⟨x,hx,hxK⟩ := properSmall K hK
    obtain ⟨j,ij⟩ := perm.total x i hx (hf.input_mem_of_pairMember iv)
    obtain ⟨v',jv⟩ := total j (perm.bounds x i j ij).2.2
    obtain ⟨Cj,Sj,cj,rj,_,ngj,aj⟩ := cells j v' jv
    obtain ⟨s',maps,es⟩ := kaplanCountableGenerator_equivariance Z basis enumerate surj pool fixB top hF perm act
      (fun x' hx' hx'K => (eq x hx x' hx' hxK hx'K i j).mp ij) (shrink K hK) hU ci cj ri rj ngi ngj
    have ss : s' = s := nmap_unique_l M Z.1 (check_ind_l M Z) F v s' s maps map
    subst s'
    obtain ⟨y,vy⟩ := valExists (G := G) (basis.pool Z) aj
    obtain ⟨p,hp⟩ := gen.inhabited
    have ey := (qval_eq_l P.laws Z gen vs vy.2).mp ⟨p,hp,es p (gen.proper p hp).1 (gen.proper p hp).2⟩
    exact ⟨j,v',jv,ey.symm ▸ vy.2⟩
  refine ⟨A,va,fun a => ⟨cover a,fun ⟨i,v,iv,vy⟩ => inside i v a.val iv vy⟩,w,ww,K7.Countable.orbitCountableAmorphous Z P.laws gen wz e ei ef hw large dis hf
    (fun i v iv => (allowed i v iv).1) ww (closure w ww) inside cover ?_ ?_⟩
  · intro i j v s y iv js vy sy
    apply Classical.byContradiction
    intro ne
    obtain ⟨μ,vm⟩ := valExists (G := G) (basis.pool Z) (allowed i v iv)
    obtain ⟨ν,vn⟩ := valExists (G := G) (basis.pool Z) (allowed j s js)
    exact distinct i j v s μ ν (hf.input_mem_of_pairMember iv) (hf.input_mem_of_pairMember js) ne iv js vm vn
      (ei ((qval_unique_l vm.2 vy).trans (qval_unique_l vn.2 sy).symm))
  · intro C _
    obtain ⟨m,hm⟩ := representative (basis.pool Z) C
    obtain ⟨d,hd⟩ := (basis.read m hm.1.1).mp (hsRoot Z hm.1)
    refine ⟨d.labels,d.countable,?_⟩
    intro i j v s a c iv js ni nj vy sy
    by_cases eq : i = j
    · subst j
      have vs := hf.1.2 i v s iv js
      subst s
      exact (ei (qval_unique_l vy sy)) ▸ Iff.rfl
    · exact kaplanCountableOrbit_agrees_outside Z P basis level hH kap rel unionSmall enumerate surj gen
        pool fixB top hU shrink d hd (hf.input_mem_of_pairMember iv) (hf.input_mem_of_pairMember js) ni nj eq
        (d₁ := v) (d₂ := s) (by
          intro k hk
          obtain ⟨r,kr⟩ := total k hk
          obtain ⟨C',a',c',rd,_,ng,_⟩ := cells k r kr
          refine ⟨C',a',r,c',rd,ng,?_,?_⟩
          · intro ki; subst k; exact hf.1.2 i r v kr iv
          · intro kj; subst k; exact hf.1.2 j r s kr js) hm.2 vy sy


#print axioms kaplanCountableHS_amorphousOrbit
#print axioms kaplanCountableHS_labelFamily
#print axioms kaplanCountableOrbit_agrees_outside
end Karagila7.Native


/-! Countable-support internal measure family, adapted from the original finite-support constructions. -/
namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing.Internal LargeCardinal InnerModel
open KY.Guarded
universe u
variable {M : Structure.{u}} {X L J H ω : M.Domain}
theorem kaplanCountableHS_normalizeNice (Z : M.Models ZF) (P : KY.Order M)
    (basis : KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    {b D t : M.Domain} (hb : M.mem b P.B)
    (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (checkHS : ∀ d s, Check_d M b d s → Allowed (hsGuard kaplanCountableGuard) P s)
    (ht : Allowed (hsGuard kaplanCountableGuard) P t) :
    ∃ n, NormalizeNice (M := M) P.B P.R P.z b D t n ∧
      Ck_bound_d P.B b D n ∧ Allowed (hsGuard kaplanCountableGuard) P n := by
  obtain ⟨n,hn⟩ := normalizeNice_exists (D := D) (t := t) Z hb
  obtain ⟨d,hd⟩ := (basis.read t ht.1).mp (hsRoot Z ht)
  have ha := (basis.read n hn.name).mpr ⟨d,fun F hF k =>
    normalizeNice_aut Z (basis.act F hF) (fixB F hF) (hd F hF k) ht.1 hn⟩
  refine ⟨n,hn,normalizeNice_bound Z hn,hsBuild Z ha ?_⟩
  intro s p hsp
  obtain ⟨⟨d,_,hds⟩,_,_⟩ := (hn.entries s p).mp hsp
  exact checkHS d s hds

end Karagila7.Native

namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing.Internal LargeCardinal InnerModel
open KY.Guarded
universe u
variable {M : Structure.{u}} {X L J H ω : M.Domain}
theorem kaplanCountableNicePool_value_iff_subset (Z : M.Models ZF) (P : KY.Order M)
    (basis : KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    {G : M.Domain → Prop} (gen : Generic_d M P.B P.R P.z G)
    {b D W T k : M.Domain} (pool : KaplanCountableNicePool (M := M) P b D W T)
    (hb : G b) (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (checkHS : ∀ d s, Check_d M b d s → Allowed (hsGuard kaplanCountableGuard) P s)
    (check : Check_d M b D k)
    {u v : (model (basis.pool Z) G).Domain} (hv : value (basis.pool Z) k v) :
    (∃ t, M.mem t T ∧ Qval_d M P.B P.R P.z G t u.val) ↔
      (model (basis.pool Z) G).MemberSubset u v := by
  constructor
  · rintro ⟨t,ht,hval⟩ x hx
    have bound := (pool.nice t).mp ((pool.read t).mp ht).1
    exact checkedBound_value_subset Z gen hb bound check hval hv.2 x.val hx
  · intro sub
    obtain ⟨t,ht⟩ := representative (basis.pool Z) u
    obtain ⟨n,nn,nB,nHS⟩ := kaplanCountableHS_normalizeNice (D := D) Z P basis (gen.proper b hb).1 fixB checkHS ht.1
    have sub' (x : (extension_l M Z P.B P.R P.z G).Domain) (hx : x ∈ u.val) : x ∈ v.val := by
      obtain ⟨w,hw⟩ := transitive (basis.pool Z) Z gen u hx
      exact hw ▸ sub w (by change w.val ∈ u.val; rw [hw]; exact hx)
    exact ⟨n,(pool.read n).mpr ⟨(pool.nice n).mpr nB,nHS⟩,
      normalizeNice_value Z P.laws gen nn check ht.2 hv.2 sub'⟩

theorem kaplanCountableFoundedBy_transitive (Z : M.Models ZF) {P : KY.Order M}
    (basis : KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    {G : M.Domain → Prop} (gen : Generic_d M P.B P.R P.z G)
    (u s y : (model (basis.pool Z) G).Domain) :
    FoundedBy (M := extension_l M Z P.B P.R P.z G) u.val s.val y.val ↔
      FoundedBy (M := model (basis.pool Z) G) u s y := by
  constructor
  · rintro ⟨D,hD,sub⟩
    obtain ⟨D',rfl⟩ := transitive (basis.pool Z) Z gen u hD
    exact ⟨D',hD,fun x h1 h2 => sub x.val h1 h2⟩
  · rintro ⟨D,hD,sub⟩
    refine ⟨D.val,hD,fun x h1 h2 => ?_⟩
    obtain ⟨w,hw⟩ := transitive (basis.pool Z) Z gen D h1
    exact hw ▸ sub w (by change w.val ∈ D.val; rw [hw]; exact h1)
      (by change w.val ∈ s.val; rw [hw]; exact h2)

/-- The internally interpreted generated measure really is exactly the set
of HS subsets passing the ground-filter-and-cell test, not a larger set of
ordinary-extension subsets. -/
theorem kaplanCountableGenerator_internal_membership (Z : M.Models ZF) (P : KY.Order M)
    (basis : KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    {G : M.Domain → Prop} (gen : Generic_d M P.B P.R P.z G)
    {b D W T k U S t : M.Domain} (pool : KaplanCountableNicePool (M := M) P b D W T)
    (hb : G b) (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (checkHS : ∀ d s, Check_d M b d s → Allowed (hsGuard kaplanCountableGuard) P s)
    (check : Check_d M b D k)
    (name : GeneratorName (M := M) P.B P.R P.z U S T t)
    {u s κ μ : (model (basis.pool Z) G).Domain}
    (hκ : value (basis.pool Z) k κ) (hu : value (basis.pool Z) U u)
    (hs : value (basis.pool Z) S s) (hμ : value (basis.pool Z) t μ)
    (Y : (model (basis.pool Z) G).Domain) :
    (model (basis.pool Z) G).mem Y μ ↔
      (model (basis.pool Z) G).MemberSubset Y κ ∧ FoundedBy (M := model (basis.pool Z) G) u s Y := by
  change Y.val ∈ μ.val ↔ _
  exact (generatorName_value Z P.laws gen name hu.2 hs.2 hμ.2 Y.val).trans
    (and_congr (kaplanCountableNicePool_value_iff_subset Z P basis gen pool hb fixB checkHS check hκ)
      (kaplanCountableFoundedBy_transitive Z basis gen u s Y))

end Karagila7.Native

namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing.Internal LargeCardinal InnerModel
open KY.Guarded
universe u
variable {M : Structure.{u}} {X L J H ω : M.Domain}
variable (Z : M.Models ZF)
include Z
theorem kaplanCountableHS_generator_normal (P : KY.Order M)
    (basis : KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    {G : M.Domain → Prop} (gen : Generic_d M P.B P.R P.z G)
    (fullZF : (extension_l M Z P.B P.R P.z G).Models ZF)
    {b D W T k U S t : M.Domain} (pool : KaplanCountableNicePool (M := M) P b D W T)
    (hb : G b) (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (checkHS : ∀ d s, Check_d M b d s → Allowed (hsGuard kaplanCountableGuard) P s)
    (check : Check_d M b D k)
    (name : GeneratorName (M := M) P.B P.R P.z U S T t)
    {u s κ μ : (model (basis.pool Z) G).Domain}
    (hκ : value (basis.pool Z) k κ) (hu : value (basis.pool Z) U u)
    (hs : value (basis.pool Z) S s) (hμ : value (basis.pool Z) t μ)
    (Ufull : (extension_l M Z P.B P.R P.z G).Domain)
    (normal : Nm_measure_d (M := extension_l M Z P.B P.R P.z G) κ.val Ufull)
    (defining : ∀ Y : (extension_l M Z P.B P.R P.z G).Domain,
      Y ∈ Ufull ↔ (extension_l M Z P.B P.R P.z G).MemberSubset Y κ.val ∧
        FoundedBy (M := extension_l M Z P.B P.R P.z G) u.val s.val Y) :
    Nm_measure_d (M := model (basis.pool Z) G) κ μ := by
  let Wmod := model (basis.pool Z) G
  let Ex := extension_l M Z P.B P.R P.z G
  let e : Wmod.Domain → Ex.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ h => Subtype.ext h
  have full (a : Wmod.Domain) (y : Ex.Domain) :
      Ex.mem y (e a) ↔ ∃ w, Wmod.mem w a ∧ e w = y := by
    constructor
    · intro hy
      obtain ⟨w,eq⟩ := transitive (basis.pool Z) Z gen a hy
      exact ⟨w,by change w.val ∈ a.val; rw [eq]; exact hy,eq⟩
    · rintro ⟨w,hw,eq⟩
      exact eq ▸ hw
  have trace (Y : Wmod.Domain) : Wmod.mem Y μ ↔ Ex.mem (e Y) Ufull := by
    exact (kaplanCountableGenerator_internal_membership Z P basis gen pool hb fixB checkHS check
      name hκ hu hs hμ Y).trans ((and_congr
        ⟨KP.kp_sub_image_l e full,fun h x hx => h (e x) hx⟩
        (kaplanCountableFoundedBy_transitive Z basis gen u s Y).symm).trans (defining (e Y)).symm)
  exact K7.normalTraceDownward fullZF (basis.zf Z gen) e inj full trace normal

end Karagila7.Native

namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing.Internal LargeCardinal InnerModel
open KY.Guarded
universe u
variable {M : Structure.{u}} {X L J H ω : M.Domain}
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z
theorem kaplanCountableGenerator_distinct (P : KY.Order M)
    (basis : KY.Guarded.Basis kaplanCountableGuard P H (KaplanCountableSupport Z ω J))
    {G : M.Domain → Prop} (gen : Generic_d M P.B P.R P.z G)
    (kap : ∀ p, M.mem p P.B ↔ KapCondition_d I X L J p)
    (rel : ∀ p q, Entry_d M p q P.R ↔ M.mem p P.B ∧ M.mem q P.B ∧ M.MemberSubset q p)
    {b i j Ci Cj ti tj : M.Domain} (hb : G b) (ne : i ≠ j)
    (ci : CheckedConditionName (M := M) P.B b X Ci ti)
    (cj : CheckedConditionName (M := M) P.B b X Cj tj)
    (ri : ∀ x p, Entry_d M x p Ci ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i p)
    (rj : ∀ x p, Entry_d M x p Cj ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x j p)
    {si sj μ ν : (model (basis.pool Z) G).Domain}
    (vsi : value (basis.pool Z) ti si) (vsj : value (basis.pool Z) tj sj)
    {κ Ui Uj : (extension_l M Z P.B P.R P.z G).Domain}
    (nj : Nm_measure_d (M := extension_l M Z P.B P.R P.z G) κ Uj)
    (acceptI : si.val ∈ Ui) (acceptJ : sj.val ∈ Uj)
    (traceI : ∀ v : (model (basis.pool Z) G).Domain, (model (basis.pool Z) G).mem v μ ↔ v.val ∈ Ui)
    (traceJ : ∀ v : (model (basis.pool Z) G).Domain, (model (basis.pool Z) G).mem v ν ↔ v.val ∈ Uj) :
    μ ≠ ν := by
  intro h
  have hsij : si.val ∈ Uj := (traceJ si).mp (h ▸ (traceI si).mpr acceptI)
  obtain ⟨A,hA,h1,h2⟩ := nj.ultra.1.2.2.2 si.val sj.val hsij acceptJ
  obtain ⟨x,hx⟩ := nj.ultra.2.1 A hA
  exact kaplanCell_values_disjoint Z P gen kap rel hb ne ci cj ri rj vsi.2 vsj.2 x (h1 x hx) (h2 x hx)

end Karagila7.Native

namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing.Internal LargeCardinal InnerModel
open KY.Guarded
universe u
variable {M : Structure.{u}} {X L J H ω : M.Domain}
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z
theorem kaplanCountableHS_amorphous_family_of_split (P : KY.Order M)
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
      (∀ μ, (model (basis.pool Z) G).mem μ A → Nm_measure_d (M := model (basis.pool Z) G) κ μ) := by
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
  refine ⟨A,w,ww,am,?_⟩
  intro μ hμ
  obtain ⟨i,v,iv,hv⟩ := (cover μ).mp hμ
  obtain ⟨_,_,_,_,_,_,av⟩ := cells i v iv
  exact normal i v μ (hf.input_mem_of_pairMember iv) iv ⟨av,hv⟩


#print axioms kaplanCountableHS_amorphous_family_of_split
end Karagila7.Native

namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal LargeCardinal
open KY.Guarded Karagila7.Native
universe u
variable {M : Structure.{u}}
theorem countableAmorphousFamily_from_prepared (ZC : M.Models ZFC)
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
    (ambient : KaplanAmbientSplitLaw ZC X J L κ U) :
    ∃ (N : Structure.{u}) (NZ : N.Models ZFDC) (κ w A : N.Domain), N.IsOmega w ∧
      Measurable_d (kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l NZ))) κ ∧ K7.Countable.Amorphous (ZFDC.models_zf_l NZ) w A ∧
      (∀ μ, N.mem μ A → Nm_measure_d κ μ) ∧
      ∃ V, K7.Countable.IsAverage (ZFDC.models_zf_l NZ) w A κ V ∧ Nm_measure_d κ V := by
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
  obtain ⟨A,wA,hwA,am,members⟩ := kaplanCountableHS_amorphous_family_of_split Z P basis tag (fun _ _ => Iff.rfl)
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
  obtain ⟨V,avg⟩ := K7.Countable.averageExists wz wA A vκ
  have nv := K7.Countable.cocountableNormalMeasure wz hwA (ZFDC.dc_l wdc hwA) am members avg wOrd
  have meas : Measurable_d (kp_pair_l (ZF.modelsKP wz)) vκ :=
    ⟨ed_cardinal_l _ wz wOrd nv.ultra nv.nonprincipal nv.complete,
      wA,V,hwA,ωEq.symm ▸ hwκ',nv.ultra,nv.nonprincipal,nv.complete⟩
  exact ⟨Wmod,wdc,vκ,wA,A,hwA,meas,am,members,V,avg,nv⟩


#print axioms countableAmorphousFamily_from_prepared
end KM7
