import KM7Amorphous
import YesMetaZFC.Model.Forcing.Proper.Generic.Countable
import YesMetaZFC.Model.Forcing.Ground.FiniteSetImage
import YesMetaZFC.Model.Forcing.Names.SequenceForcing
import Karagila7Kaplan.SplitAssembly
import KM7NoTournament
import KM7Average

/-! Karagila bounty #7, supplement to verified archive at 2b510b31904af935b19f103912245aa005b316b3.
This source compiles beside the extracted collaborator package.
It proves an actual internal amorphous family of normal measures and
a cofinite average from Con(ZFC + a measurable). It does not yet classify
ALL normal measures or prove the DC version.
The splitting and preparation proofs are adapted, with acknowledgment,
from the archive's Karagila7Kaplan/SplitAssembly.lean and KM7NoTournament.lean. -/


/-! Internal finite support transfer. Ground finiteness is measured by a
natural number of the ground model, not by an external Lean list. -/
namespace K7
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {B R z : M.Domain} {G : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (gen : Generic_d M B R z G)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "Ex" => extension_l M Z B R z G
include O gen

/-- Any internal ZF subset of the evaluations of an internally finite ground
set of names is internally finite. No ground enumeration is required to be
hereditarily symmetric: first count the actual values in the full extension,
then reflect internal finiteness through the member-full embedding. -/
theoremₛ finiteCaptured {W : Structure.{v}} (WZ : W.Models ZF)
    (e : W.Domain → Ex.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, Ex.mem y (e a) ↔ ∃ b, W.mem b a ∧ e b = y)
    {ω E : M.Domain} (hw : M.IsOmega ω) (fin : Finite_d I ω E)
    {w A : W.Domain} (ww : W.IsOmega w)
    (captured : ∀ a, W.mem a A → ∃ t, M.mem t E ∧ Qval_d M B R z G t (e a)) :
    Finite_d (kp_pair_l (ZF.modelsKP WZ)) w A := by
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨j,jv,jf,ji⟩ := check_map_l O Z gen hb
  obtain ⟨Y,hY⟩ := ng_set_l O Z gen E
  have EZ := preserves_zf_l O Z gen
  let IE := kp_pair_l (ZF.modelsKP EZ)
  have jω : Ex.IsOmega (j ω) := image_omega_kp_l j ji jf Z (ZF.modelsKP EZ) hw
  obtain ⟨n,hn,nb⟩ := fin
  have bound : Ex.CardinalLessOrEqual IE Y (j n) :=
    ng_cardinal_bound_l O Z gen hb (hw.members_areOrdinals (ZF.modelsKP Z) n hn) nb hY j ji jf jv
  have fy : Finite_d IE (j ω) Y := ⟨j n,(image_member_l j ji jf).mpr hn,bound⟩
  have sub : Ex.MemberSubset (e A) Y := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := (ef A x).mp hx
    obtain ⟨t,ht,hv⟩ := captured a ha
    exact (hY (e a)).mpr ⟨t,ht,hv⟩
  have ew : e w = j ω := KP.kp_omega_image_eq_l (ZF.modelsKP WZ) (ZF.modelsKP EZ) e ei ef ww jω
  exact (image_finite_set_iff_l WZ EZ e ei ef ww (ew.symm ▸ jω)).mpr
    (ew.symm ▸ ZF.finite_subset_l IE EZ fy sub)

/-- A ground function taking labels to names induces an actual function in
the full generic extension, and is injective if distinct labels evaluate
to distinct values. This function is *not* assumed to be in the HS model. -/
theoremₛ evaluatedInjection {b L S f : M.Domain} (hb : G b)
    (hf : M.IsSetFunctionFromTo I f L S)
    (hn : ∀ i t, Entry_d M i t f → Name_d M B t)
    (e : M.Domain → Ex.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, Ex.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    (ev : ∀ a t, Check_d M b a t → Qval_d M B R z G t (e a))
    {A : Ex.Domain}
    (inside : ∀ i t y, Entry_d M i t f → Qval_d M B R z G t y → Ex.mem y A)
    (distinct : ∀ i j t s y, Entry_d M i t f → Entry_d M j s f →
      Qval_d M B R z G t y → Qval_d M B R z G s y → i = j) :
    Ex.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z gen))) (e L) A := by
  have EZ := preserves_zf_l O Z gen
  let IE := kp_pair_l (ZF.modelsKP EZ)
  obtain ⟨q,hq⟩ := nseq_exists_l M Z (gen.proper b hb).1 hf hn
  obtain ⟨F,hF⟩ := name_value_l (R := R) (z := z) (U := G) hq.1
  obtain ⟨rel,read⟩ := nseq_value_l O Z gen (gen.proper b hb).1 hq hF e ev
  have total x (hx : Ex.mem x (e L)) : ∃ y, Ex.mem y A ∧ Entry_d Ex x y F := by
    obtain ⟨i,hi,rfl⟩ := (ef L x).mp hx
    obtain ⟨t,_,it⟩ := hf.2.2 i hi
    obtain ⟨y,ty⟩ := name_value_l (R := R) (z := z) (U := G) (hn i t it)
    exact ⟨y,inside i t y it ty,(read _ _).mpr ⟨i,t,it,rfl,ty⟩⟩
  refine ⟨F,⟨⟨⟨rel,?_⟩,fun x => ⟨fun hx => (total x hx).elim fun y h => ⟨y,h.2⟩,?_⟩,total⟩,?_⟩⟩
  · intro x y v xy xv
    obtain ⟨i,t,it,ix,ty⟩ := (read x y).mp xy
    obtain ⟨j,s,js,jx,sv⟩ := (read x v).mp xv
    have ij := ei (ix.trans jx.symm)
    subst j
    have ts := hf.1.2 i t s it js
    subst s
    exact qval_unique_l ty sv
  · rintro ⟨y,xy⟩
    obtain ⟨i,t,it,hix,_⟩ := (read x y).mp xy
    exact (ef L x).mpr ⟨i,hf.input_mem_of_pairMember it,hix⟩
  · intro x x' y xy x'y
    obtain ⟨i,t,it,ix,ty⟩ := (read x y).mp xy
    obtain ⟨j,s,js,jx,sy⟩ := (read x' y).mp x'y
    exact ix.symm.trans ((congrArg e (distinct i j t s y it js ty sy)).trans jx)

omit O gen in
/-- Range of a ground function on the finite part of its domain is a finite
ground set of names. The graph is restricted internally; no external list
or external enumeration of a nonstandard finite support is used. -/
theoremₛ finiteNameRange {ω L S f E : M.Domain} (hw : M.IsOmega ω)
    (hf : M.IsSetFunctionFromTo I f L S) (fin : Finite_d I ω E) :
    ∃ T, Finite_d I ω T ∧ ∀ t, M.mem t T ↔ ∃ i, M.mem i E ∧ Entry_d M i t f := by
  obtainₛ D,hD := ⟪i ∈ E | i ∈ L⟫
  obtainₛ g,hg := ⟪f ↾ D⟫ using I
  have gf := hg.isSetFunctionFromTo hf (fun i hi => ((hD i).mp hi).2)
  obtainₛ T,hT := ⟪ranₛ(g)⟫
  have fn : M.IsSetFunctionFromTo I g D T :=
    ⟨gf.1,gf.2.1,fun i hi => (gf.2.2 i hi).imp fun t h => ⟨(hT t).mpr ⟨i,h.2⟩,h.2⟩⟩
  have on : M.IsSetSurjectiveOnto I g D T := fun t ht =>
    ((hT t).mp ht).imp fun i it => ⟨gf.input_mem_of_pairMember it,it⟩
  refine ⟨T,ZF.finite_image_l I Z hw (ZF.finite_subset_l I Z fin (fun i hi => ((hD i).mp hi).1)) fn on,?_⟩
  intro t
  constructor
  · intro ht
    obtain ⟨i,it⟩ := (hT t).mp ht
    obtain ⟨di,fi⟩ := (hg.2 i t).mp it
    exact ⟨i,((hD i).mp di).1,fi⟩
  · rintro ⟨i,hi,it⟩
    exact (hT t).mpr ⟨i,(hg.2 i t).mpr ⟨(hD i).mpr ⟨hi,hf.input_mem_of_pairMember it⟩,it⟩⟩

/-- A genuine internal orbit with all labels distinct and with the
outside-support transposition property is amorphous. Only the finite
support property of the action remains to be supplied by the actual
Kaplan construction; the entire internal cardinality conclusion is proved. -/
theoremₛ orbitAmorphous {W : Structure.{v}} (WZ : W.Models ZF)
    (e : W.Domain → Ex.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, Ex.mem y (e a) ↔ ∃ b, W.mem b a ∧ e b = y)
    {ω S f : M.Domain} (hw : M.IsOmega ω)
    (hf : M.IsSetFunctionFromTo I f ω S)
    (hn : ∀ i t, Entry_d M i t f → Name_d M B t)
    {w A : W.Domain} (ww : W.IsOmega w)
    (inside : ∀ i t y, Entry_d M i t f → Qval_d M B R z G t y → Ex.mem y (e A))
    (cover : ∀ a, W.mem a A → ∃ i t, Entry_d M i t f ∧ Qval_d M B R z G t (e a))
    (distinct : ∀ i j t s y, Entry_d M i t f → Entry_d M j s f →
      Qval_d M B R z G t y → Qval_d M B R z G s y → i = j)
    (homogeneous : ∀ C, W.MemberSubset C A → ∃ E, Finite_d I ω E ∧
      ∀ i j t s a c, Entry_d M i t f → Entry_d M j s f → ¬ M.mem i E → ¬ M.mem j E →
        Qval_d M B R z G t (e a) → Qval_d M B R z G s (e c) → (W.mem a C ↔ W.mem c C)) :
    Amorphous WZ w A := by
  classical
  let IW := kp_pair_l (ZF.modelsKP WZ)
  refine ⟨?_,?_⟩
  · intro fin
    obtain ⟨b,hb⟩ := gen.inhabited
    obtain ⟨j,jv,jf,ji⟩ := check_map_l O Z gen hb
    have EZ := preserves_zf_l O Z gen
    let IE := kp_pair_l (ZF.modelsKP EZ)
    have jω : Ex.IsOmega (j ω) := image_omega_kp_l j ji jf Z (ZF.modelsKP EZ) hw
    have ew : e w = j ω := KP.kp_omega_image_eq_l (ZF.modelsKP WZ) (ZF.modelsKP EZ) e ei ef ww jω
    have fa : Finite_d IE (j ω) (e A) := ew ▸ (image_finite_set_iff_l WZ EZ e ei ef ww (ew.symm ▸ jω)).mp fin
    obtain ⟨n,nn,an⟩ := fa
    obtain ⟨g,ga⟩ := evaluatedInjection Z O gen hb hf hn j ji jf jv inside distinct
    obtain ⟨h,ha⟩ := an
    exact ZF.omega_not_le_finite_l IE EZ jω n nn (ZF.exists_compositionInjection EZ IE ga ha)
  · intro C sub
    obtain ⟨E,fin,agree⟩ := homogeneous C sub
    obtain ⟨T,ft,read⟩ := finiteNameRange Z hw hf fin
    by_cases hit : ∃ i t a, Entry_d M i t f ∧ ¬ M.mem i E ∧ Qval_d M B R z G t (e a) ∧ W.mem a C
    · obtain ⟨i,t,a,it,ni,va,ac⟩ := hit
      obtainₛ D,hD := ⟪x ∈ A | x ∉ C⟫
      have fd := finiteCaptured Z O gen WZ e ei ef hw ft ww (A := D) (fun x hx => by
        obtain ⟨xa,nc⟩ := (hD x).mp hx
        obtain ⟨j,s,js,vx⟩ := cover x xa
        have je : M.mem j E := Classical.byContradiction (fun nj => nc ((agree i j t s a x it js ni nj va vx).mp ac))
        exact ⟨s,(read s).mpr ⟨j,je,js⟩,vx⟩)
      exact .inr ⟨D,fd,fun x xa nd => Classical.byContradiction (fun nc => nd ((hD x).mpr ⟨xa,nc⟩))⟩
    · exact .inl (finiteCaptured Z O gen WZ e ei ef hw ft ww (A := C) (fun x xc => by
        obtain ⟨i,t,it,vx⟩ := cover x (sub x xc)
        have hi : M.mem i E := Classical.byContradiction (fun ni => hit ⟨i,t,x,it,ni,vx,xc⟩)
        exact ⟨t,(read t).mpr ⟨i,hi,it⟩,vx⟩))

#print axioms finiteCaptured
#print axioms evaluatedInjection
#print axioms finiteNameRange
#print axioms orbitAmorphous
end K7


/-! The actual hereditary-symmetric orbit is amorphous: the finite cardinal
bound is obtained in the full extension and reflected into the HS model.
In particular an internally finite support need not be externally finite. -/
set_option autoImplicit false
namespace Karagila7.Native
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing.Internal LargeCardinal InnerModel
open KY.Guarded
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {X J H ω : M.Domain}
include Z

theorem kaplanHS_amorphousOrbit (P : KY.Order M)
    (basis : KY.Guarded.Basis kaplanGuard P H (KaplanSupport Z ω J))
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
    {b D W T U u S f N t : M.Domain} (pool : KaplanNicePool (M := M) P b D W T)
    (fixB : ∀ F, M.mem F H → Entry_d M b b F)
    (top : ∀ p, M.mem p P.B → Entry_d M p b P.R)
    (hU : Check_d M b U u) (hw : M.IsOmega ω)
    (shrink : ∀ K, M.mem K J → ∀ Y, M.mem Y U → ∃ Y', M.mem Y' U ∧
      ∀ x, M.mem x Y' → M.mem x Y ∧ ¬ M.mem x K)
    (hf : M.IsSetFunctionFromTo I f ω S)
    (on : ∀ v, M.mem v S → ∃ i, Entry_d M i v f)
    (cells : ∀ i v, Entry_d M i v f → ∃ C a, CheckedConditionName (M := M) P.B b X C a ∧
        (∀ x p, Entry_d M x p C ↔ M.mem x X ∧ M.mem p P.B ∧ Entry_d M x i p) ∧
        Allowed (hsGuard kaplanGuard) P a ∧ GeneratorName (M := M) P.B P.R P.z u a T v ∧
        Allowed (hsGuard kaplanGuard) P v)
    (orbit : OrbitSource (M := M) H S N) (tn : Ng_name_d M P.B N t)
    (ht : Allowed (hsGuard kaplanGuard) P t)
    (distinct : ∀ i j v w (μ ν : (model (basis.pool Z) G).Domain), M.mem i ω → M.mem j ω → i ≠ j →
      Entry_d M i v f → Entry_d M j w f → value (basis.pool Z) v μ → value (basis.pool Z) w ν → μ ≠ ν) :
    ∃ A : (model (basis.pool Z) G).Domain, value (basis.pool Z) t A ∧
      (∀ a : (model (basis.pool Z) G).Domain, (model (basis.pool Z) G).mem a A ↔
        ∃ i v, Entry_d M i v f ∧ Qval_d M P.B P.R P.z G v a.val) ∧
      ∃ w, (model (basis.pool Z) G).IsOmega w ∧ K7.Amorphous (basis.zf Z gen) w A := by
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
  have allowed i v (iv : Entry_d M i v f) : Allowed (hsGuard kaplanGuard) P v := by
    obtain ⟨_,_,_,_,_,_,h⟩ := cells i v iv
    exact h
  have total i (hi : M.mem i ω) : ∃ v, Entry_d M i v f :=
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
    obtain ⟨s',maps,es⟩ := kaplanGenerator_equivariance Z basis enumerate surj pool fixB top hF perm act
      (fun x' hx' hx'K => (eq x hx x' hx' hxK hx'K i j).mp ij) (shrink K hK) hU ci cj ri rj ngi ngj
    have ss : s' = s := nmap_unique_l M Z.1 (check_ind_l M Z) F v s' s maps map
    subst s'
    obtain ⟨y,vy⟩ := valExists (G := G) (basis.pool Z) aj
    obtain ⟨p,hp⟩ := gen.inhabited
    have ey := (qval_eq_l P.laws Z gen vs vy.2).mp ⟨p,hp,es p (gen.proper p hp).1 (gen.proper p hp).2⟩
    exact ⟨j,v',jv,ey.symm ▸ vy.2⟩
  refine ⟨A,va,fun a => ⟨cover a,fun ⟨i,v,iv,vy⟩ => inside i v a.val iv vy⟩,w,ww,K7.orbitAmorphous Z P.laws gen wz e ei ef hw hf
    (fun i v iv => (allowed i v iv).1) ww inside cover ?_ ?_⟩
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
    refine ⟨d.labels,d.finite,?_⟩
    intro i j v s a c iv js ni nj vy sy
    by_cases eq : i = j
    · subst j
      have vs := hf.1.2 i v s iv js
      subst s
      exact (ei (qval_unique_l vy sy)) ▸ Iff.rfl
    · exact kaplanOrbit_agrees_outside Z P basis level hH kap rel unionSmall enumerate surj gen
        pool fixB top hU shrink d hd (hf.input_mem_of_pairMember iv) (hf.input_mem_of_pairMember js) ni nj eq
        (d₁ := v) (d₂ := s) (by
          intro k hk
          obtain ⟨r,kr⟩ := total k hk
          obtain ⟨C',a',c',rd,_,ng,_⟩ := cells k r kr
          refine ⟨C',a',r,c',rd,ng,?_,?_⟩
          · intro ki; subst k; exact hf.1.2 i r v kr iv
          · intro kj; subst k; exact hf.1.2 j r s kr js) hm.2 vy sy

#print axioms kaplanHS_amorphousOrbit
end Karagila7.Native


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
theorem kaplanHS_amorphous_family_of_split (P : KY.Order M)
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
      (∀ μ, (model (basis.pool Z) G).mem μ A → Nm_measure_d (M := model (basis.pool Z) G) κ μ) := by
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
  refine ⟨A,w,ww,am,?_⟩
  intro μ hμ
  obtain ⟨i,v,iv,hv⟩ := (cover μ).mp hμ
  obtain ⟨_,_,_,_,_,_,av⟩ := cells i v iv
  exact normal i v μ (hf.input_mem_of_pairMember iv) iv ⟨av,hv⟩

#print axioms kaplanHS_amorphous_family_of_split
end Karagila7.Native


/-! The existing Kaplan fusion construction yields an actual ZF model
with an amorphous set of normal measures and an internal cofinite average.
Adapted from the collaborator's `KM7NoTournament.lean` preparation proof. -/
set_option autoImplicit false
namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal LargeCardinal
open KY.Guarded Karagila7.Native
universe u
variable {M : Structure.{u}}
theorem amorphousFamily_from_prepared (ZC : M.Models ZFC)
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
    (ambient : KaplanAmbientSplitLaw ZC X J ω κ U) :
    ∃ (N : Structure.{u}) (NZ : N.Models ZF) (κ w A : N.Domain), N.IsOmega w ∧
      Measurable_d (kp_pair_l (ZF.modelsKP NZ)) κ ∧ K7.Amorphous NZ w A ∧
      (∀ μ, N.mem μ A → Nm_measure_d κ μ) ∧
      ∃ V, K7.IsAverage NZ w A κ V ∧ Nm_measure_d κ V := by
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
  obtain ⟨A,wA,hwA,am,members⟩ := kaplanHS_amorphous_family_of_split Z P basis tag (fun _ _ => Iff.rfl)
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
  obtain ⟨V,avg⟩ := K7.averageExists wz wA A vκ
  have nv := K7.cofiniteNormalMeasure wz hwA am members avg wOrd
  have meas : Measurable_d (kp_pair_l (ZF.modelsKP wz)) vκ :=
    ⟨ed_cardinal_l _ wz wOrd nv.ultra nv.nonprincipal nv.complete,
      wA,V,hwA,ωEq.symm ▸ hwκ',nv.ultra,nv.nonprincipal,nv.complete⟩
  exact ⟨Wmod,wz,vκ,wA,A,hwA,meas,am,members,V,avg,nv⟩

/-- A genuine ZF model of the amorphous-family statement, from the sole
consistency premise of a measurable cardinal. This does not yet assert
that every normal measure belongs to this family or its average. -/
theorem model_amorphousFamily (con : Consistent KY.Source) :
    ∃ (N : Structure.{0}) (NZ : N.Models ZF) (κ w A : N.Domain), N.IsOmega w ∧
      Measurable_d (kp_pair_l (ZF.modelsKP NZ)) κ ∧ K7.Amorphous NZ w A ∧
      (∀ μ, N.mem μ A → Nm_measure_d κ μ) ∧
      ∃ V, K7.IsAverage NZ w A κ V ∧ Nm_measure_d κ V := by
  obtain ⟨N,C,κ,meas,enum,surj⟩ := KY.countableSource con
  obtain ⟨U,ul,np,cc,norm⟩ := measurable_normal_l _ (ZFC.models_zfdc_l C) meas
  have μ : Nm_measure_d κ U := ⟨ul,np,cc,norm⟩
  obtain ⟨card,ω,_,hw,ωκ,_⟩ := meas
  obtain ⟨X,J,e,hX,hJ,large,he,eJ,unionSmall,properSmall,shrink⟩ :=
    kaplanActualGround_exists C hw card.1 ωκ μ
  have fusion := fusionLawOfHead C hw card.1 ωκ μ hX hJ (kaplanHeadLaw_actual C hw card.1 ωκ μ hX hJ)
  exact amorphousFamily_from_prepared C enum surj hw card.1 ωκ
    (fun x hx => ((hX x).mp hx).1) ⟨κ,μ.ultra.1.2.1⟩
    eJ he unionSmall properSmall shrink (splitLawOfFusion C μ card.1 large fusion)

#print axioms amorphousFamily_from_prepared
#print axioms model_amorphousFamily
end KM7
