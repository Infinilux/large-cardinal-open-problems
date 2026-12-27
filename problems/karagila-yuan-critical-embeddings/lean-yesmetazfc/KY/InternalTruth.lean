import KY.InternalMap

/-! Transfer every internal satisfaction assertion along an elementary
map to an inner structure and back along its membership-full inclusion.
The full assignment space is rebuilt after inclusion via image_ssat_l.
This avoids any well-foundedness assumption on the source. -/
namespace KY.RealLift
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {Z : M.Models ZF} {W : N.Models ZF}
  (L : RealLift Z W)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
variable {ω c X R a n F r f : M.Domain}

theorem jModel (h : Smem_d I c X R) : Smem_d J (L.j c) (L.j X) (L.j R) := by
  let ρ : Env M 3 := ⟨fun i => [R,X,c].get i,fun _ => c⟩
  let φ : Formula 1 3 := smem_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1) .newest
  exact (smem_sat_l J (image_env_l L.j ρ) (.bound 2) (.bound 1) .newest).mp
    ((L.elem φ (by simp -implicitDefEqProofs [φ]) ρ).mp
      ((smem_sat_l I ρ (.bound 2) (.bound 1) .newest).mpr h))

theorem jCode (h : Sformula_d I ω a n F r) :
    Sformula_d J (L.j ω) (L.j a) (L.j n) (L.j F) (L.j r) := by
  let ρ : Env M 5 := ⟨fun i => [r,F,n,a,ω].get i,fun _ => a⟩
  let φ : Formula 1 5 := sformula_m (𝒞 := kpair_convention_l)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  exact (sformula_sat_l J W.1 (image_env_l L.j ρ) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mp
    ((L.elem φ (by simp -implicitDefEqProofs [φ]) ρ).mp
      ((sformula_sat_l I Z.1 ρ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mpr h))

theorem jTruth : Satisfies_d I ω c a f ↔ Satisfies_d J (L.j ω) (L.j c) (L.j a) (L.j f) := by
  let ρ : Env M 4 := ⟨fun i => [f,a,c,ω].get i,fun _ => f⟩
  let φ : Formula 1 4 := satisfies_m (𝒞 := kpair_convention_l) (.bound 3) (.bound 2) (.bound 1) .newest
  exact (satisfies_sat_l I Z.1 ρ (.bound 3) (.bound 2) (.bound 1) .newest).symm.trans
    ((L.elem φ (by simp -implicitDefEqProofs [φ]) ρ).trans
      (satisfies_sat_l J W.1 (image_env_l L.j ρ) (.bound 3) (.bound 2) (.bound 1) .newest))

theorem jFunction (h : M.IsSetFunctionFromTo I f ω X) :
    N.IsSetFunctionFromTo J (L.j f) (L.j ω) (L.j X) := by
  let ρ : Env M 3 := ⟨fun i => [X,ω,f].get i,fun _ => f⟩
  let φ : Formula 1 3 := Formula.isFunctionFromTo kpair_convention_l (.bound 2) (.bound 1) .newest
  exact (Formula.satisfies_isFunctionFromTo_iff J W.1 (image_env_l L.j ρ) (.bound 2) (.bound 1) .newest).mp
    ((L.elem φ (by simp -implicitDefEqProofs [φ]) ρ).mp
      ((Formula.satisfies_isFunctionFromTo_iff I Z.1 ρ (.bound 2) (.bound 1) .newest).mpr h))

theorem jOmega (hw : M.IsOmega ω) : N.IsOmega (L.j ω) := by
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  exact (Formula.satisfies_isOmega_iff (image_env_l L.j ρ) .newest).mp
    ((L.elem (Formula.isOmega .newest) (by simp -implicitDefEqProofs) ρ).mp
      ((Formula.satisfies_isOmega_iff ρ .newest).mpr hw))

variable (hw : M.IsOmega ω) (fw : L.π ω = ω) (fixed : ∀ n, M.mem n ω → L.π n = n)
include hw fw fixed
theorem internalTruth (src : Smem_d I c X R) (form : Sformula_d I ω a n F r)
    (hf : M.IsSetFunctionFromTo I f ω X) :
    Satisfies_d I ω c a f ↔ Satisfies_d I ω (L.π c) a (L.π f) := by
  have sm := L.jModel src
  have code := L.jCode form
  have fn := L.jFunction hf
  have hw' : M.IsOmega (L.i (L.j ω)) := (show M.IsOmega (L.π ω) by rw [fw]; exact hw)
  have sm' := image_smem_l L.i L.inj L.full (ZF.modelsKP W) (ZF.modelsKP Z) sm
  have form' : Sformula_d I (L.i (L.j ω)) (L.π a) (L.π n) (L.π F) (L.π r) :=
    ⟨image_kpair_l L.i L.full code.1,
      (image_sfm_l L.i L.inj L.full W Z (L.jOmega hw) hw').mp code.2.1,
      (image_member_l L.i L.inj L.full).mpr code.2.2⟩
  obtain ⟨E,space⟩ := ZF.exists_functionSpace W J (L.j ω) (L.j X)
  obtain ⟨D,space'⟩ := ZF.exists_functionSpace Z I (L.i (L.j ω)) (L.i (L.j X))
  have changed : Satisfies_d J (L.j ω) (L.j c) (L.j a) (L.j f) ↔
      Satisfies_d I (L.π ω) (L.π c) (L.π a) (L.π f) :=
    (satisfies_decode_l J W.1 sm.1 code space).trans
      ((image_ssat_l L.i L.inj L.full W Z (L.jOmega hw) hw' code.2.1 code.2.2 space space'
        ((space (L.j f)).mpr fn)).trans (satisfies_decode_l I Z.1 sm'.1 form' space').symm)
  rw [fw,L.codeFix hw fixed form] at changed
  exact L.jTruth.trans changed

theorem restrict (amen : Amenable Z L.π) (ne : ∃ a, M.mem a X) :
    ∃ j, Pure Z ω X (L.π X) j ∧ ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ L.π x = y := by
  obtain ⟨j,fn,gr⟩ := amen X
  obtain ⟨c,R,src⟩ := codeMem Z ne
  have dst := image_smem_l L.i L.inj L.full (ZF.modelsKP W) (ZF.modelsKP Z) (L.jModel src)
  have inj : M.IsSetInjectionFromTo I j X (L.π X) := by
    refine ⟨fn,fun x y z xz yz => ?_⟩
    exact BoundedMap.inj Z L.bounded (((gr x z).mp xz).2.trans ((gr y z).mp yz).2.symm)
  obtain ⟨C,codes⟩ := scode_exists_l I Z hw
  refine ⟨j,⟨c,R,L.π c,L.π R,src,dst,inj,C,codes,?_⟩,gr⟩
  intro a h k ha hh hk assign
  obtain ⟨n,F,r,form⟩ := (codes a).mp ha
  have mapped := L.fn hh
  rw [fw] at mapped
  have eq : L.π h = k := by
    apply graphEq Z mapped hk
    intro i y iy
    have hi := mapped.input_mem_of_pairMember iy
    obtain ⟨x,hx,ix⟩ := hh.2.2 i hi
    have edge := L.edge ix
    rw [fixed i hi] at edge
    exact (mapped.1.2 _ _ _ edge iy) ▸ assign i hi x (L.π x) ix ((gr _ _).mpr ⟨hx,rfl⟩)
  rw [← eq]
  exact L.internalTruth hw fw fixed src form hh
end KY.RealLift
