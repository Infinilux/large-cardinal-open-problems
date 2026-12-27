import KY.Raw

/-! An internal sequence of equivalence classes, bounded to the function
space V^κ. No simultaneous choice of representatives is used. -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Along / alongCode (U h g f) in M :=
  ⟪∃ D ∈ U, ∀ i ∈ D, ∃ a x, Rd_entry_d(i,a,h) ∧ Rd_entry_d(i,x,g) ∧ Rd_entry_d(a,x,f)⟫

variable {κ U : M.Domain} (up : Ultrapower Z κ U)
local_alias "F" => (Ultrapower.measure up).ultra.1
local_alias "N" => nu_structure_l (kp_pair_l (ZF.modelsKP Z)) (Ultrapower.measure up).ultra.1 Z

/-- Decode the assertion j(f)([h]) = [g] into an actual formula of M. -/
theorem alongIff (h g : Nu_rep_m I κ) {f : M.Domain} {b : N.Domain}
    (image : Nu_image_d I F f b) :
    Rd_entry_d (M := N) (nu_class_l I F h) (nu_class_l I F g) b ↔ Along U h.graph g.graph f := by
  obtain ⟨c,hc,rfl⟩ := image
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  have closed : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  let r : Fin 3 → Nu_rep_m I κ := Fin.cases h (Fin.cases g (fun _ => c))
  let env : Env N 3 := ⟨fun i => nu_class_l I F (r i),fun _ => nu_class_l I F c⟩
  have los := (source_core_sat_l φ env).symm.trans
    (ky_los Z up.measure.ultra up.choice (source_core_l φ) (source_core_closed_l φ closed)
      r env (fun _ => rfl) f)
  have read i (ik : M.mem i κ) a x (ia : Rd_entry_d i a h.graph)
      (ix : Rd_entry_d i x g.graph) :
      Nu_point_d (ZF.modelsKP Z) (source_core_l φ) r f i ↔ Rd_entry_d a x f := by
    let w : Fin 3 → M.Domain := Fin.cases a (Fin.cases x (fun _ => f))
    let ρ : Env M 3 := ⟨w,fun _ => f⟩
    have point := nu_point_decode_l Z (source_core_l φ) r f i w
      (Fin.cases ia (Fin.cases ix (fun _ => hc i ik)))
    exact point.trans ((source_core_sat_l φ ρ).trans
      (rd_entry0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)))
  refine ((rd_entry0_sat_l up.zf.1 env (.bound 0) (.bound 1) (.bound 2)).symm.trans los).trans ?_
  constructor
  · rintro ⟨D,du,all⟩
    refine ⟨D,du,fun i hi => ?_⟩
    have ik := up.measure.ultra.1.1 D du i hi
    obtain ⟨a,ia⟩ := h.total_l I ik
    obtain ⟨x,ix⟩ := g.total_l I ik
    exact ⟨a,x,ia,ix,(read i ik a x ia ix).mp (all i hi)⟩
  · rintro ⟨D,du,all⟩
    refine ⟨D,du,fun i hi => ?_⟩
    obtain ⟨a,x,ia,ix,ax⟩ := all i hi
    exact (read i (up.measure.ultra.1.1 D du i hi) a x ia ix).mpr ax

theorem boundedRep {V : M.Domain} {v x : N.Domain} (image : Nu_image_d I F V v)
    (xv : N.mem x v) :
    ∃ g : Nu_rep_m I κ, Fn0_d κ V g.graph ∧ nu_class_l I F g = x := by
  obtain ⟨c,hc,rfl⟩ := image
  obtain ⟨f,rfl⟩ := Quotient.exists_rep x
  change Nu_mem_d I U f c at xv
  obtain ⟨D,du,point⟩ := xv
  have large i (hi : M.mem i D) : ∃ y, Rd_entry_d i y f.graph ∧ M.mem y V := by
    obtain ⟨y,z,iy,iz,yz⟩ := point i hi
    have eq := c.function.2 i z V iz (hc i (up.measure.ultra.1.1 D du i hi))
    exact ⟨y,iy,eq ▸ yz⟩
  obtain ⟨i,hi⟩ := up.measure.ultra.2.1 D du
  obtain ⟨y,_,yv⟩ := large i hi
  obtainₛ R, hr := ⟪ranₛ(f.graph)⟫ via f.function, f.domain
  have fr : M.IsSetFunctionFromTo I f.graph κ R :=
    ⟨f.function,f.domain,fun j hj => (f.total_l I hj).imp fun z jz => ⟨(hr z).mpr ⟨j,jz⟩,jz⟩⟩
  obtain ⟨G,cut⟩ := mh_cut_exists_l Z (fn0_of_function_l (ZF.modelsKP Z) fr) yv
  have fg := fn0_function_l (ZF.modelsKP Z) cut.1
  let g : Nu_rep_m I κ := ⟨G,fg.1,fg.2.1⟩
  refine ⟨g,cut.1,(nu_class_eq_l I F g f).mpr ⟨D,du,fun j hj => ?_⟩⟩
  obtain ⟨z,jz,zv⟩ := large j hj
  exact ⟨z,z,cut.2.1 j (up.measure.ultra.1.1 D du j hj) z zv jz,jz,rfl⟩

set_predicate Represents / repCode (κ V U O h n g) in M :=
  ⟪Fn0_d(κ,V,g) ∧ ∃ f, InOrbit(O,n,f) ∧ Along(U,h,g,f)⟫

/-- The domain is the model's ω. L(n) contains precisely the graphs of
the bounded representatives of a single value, even in a nonstandard M. -/
def UncodedInTarget (ω V : M.Domain) : Prop :=
  ∃ W v L T, Nu_image_d I F ω W ∧ Nu_image_d I F V v ∧ Fn0_d ω T L ∧
    (∀ n, M.mem n ω → ∀ D, Rd_entry_d n D L →
      (∃ g, M.mem g D) ∧ (∀ g, M.mem g D → Fn0_d κ V g) ∧
      ∃ x, N.mem x v ∧ ∀ g : Nu_rep_m I κ, Fn0_d κ V g.graph →
        (M.mem g.graph D ↔ nu_class_l I F g = x)) ∧
    ¬ ∃ w, Fn0_d (M := N) W v w ∧ ∀ n, M.mem n ω → ∀ D, Rd_entry_d n D L →
      ∀ i, Nu_image_d I F n i → ∃ g : Nu_rep_m I κ, M.mem g.graph D ∧
        Rd_entry_d (M := N) i (nu_class_l I F g) w

theorem codeOmission {ω V O : M.Domain}
    (om : Omitted (N := N) (Nu_image_d I F) ω V O) : UncodedInTarget Z up ω V := by
  obtain ⟨W,v,η,ew,ev,good,bad⟩ := om
  obtain ⟨h,rfl⟩ := Quotient.exists_rep η
  obtainₛ P, hp := ⟪κ × V⟫ using I
  obtainₛ R, hr := ⟪𝒫(P)⟫
  obtainₛ T, ht := ⟪𝒫(R)⟫
  obtainₛ (point) L, fn, graph := ⟪n ∈ ω ↦ D ∈ T |
    ∀ g, g ∈ D ↔ g ∈ R ∧ Represents(κ,V,U,O,⌜h.graph⌝ₛ,n,g)⟫ using I
  case value =>
    intro n _
    obtainₛ D, hd := ⟪g ∈ R | Represents(κ,V,U,O,⌜h.graph⌝ₛ,n,g)⟫
    exact ⟨D,(ht D).mpr (fun g hg => ((hd g).mp hg).1),hd,
      fun E he => Z.1.eq_of_same_members D E fun g => (hd g).trans (he g).symm⟩
  have decode n D (nd : Rd_entry_d n D L) (g : Nu_rep_m I κ) (gf : Fn0_d κ V g.graph) :
      M.mem g.graph D ↔ AtImage (N := N) (Nu_image_d I F) O (nu_class_l I F h) n (nu_class_l I F g) := by
    have gr : M.mem g.graph R := (hr _).mpr (fun p pg => (hp p).mpr (gf.1 p pg))
    refine (((graph n D).mp nd).2 g.graph).trans ?_
    constructor
    · rintro ⟨_,_,f,ofn,along⟩
      obtain ⟨b,eb⟩ := up.elementary.1 f
      exact ⟨f,ofn,b,eb,(alongIff Z up h g eb).mpr along⟩
    · rintro ⟨f,ofn,b,eb,entry⟩
      exact ⟨gr,gf,f,ofn,(alongIff Z up h g eb).mp entry⟩
  refine ⟨W,v,L,T,ew,ev,fn0_of_function_l (ZF.modelsKP Z) fn,?_,?_⟩
  · intro n hn D nd
    obtain ⟨x,xv,hx,uniq⟩ := good n hn
    obtain ⟨f,ff,rfl⟩ := boundedRep Z up ev xv
    refine ⟨⟨f.graph,(decode n D nd f ff).mpr hx⟩,fun g hg => ((((graph n D).mp nd).2 g).mp hg).2.1,_,xv,fun g gf => ?_⟩
    exact (decode n D nd g gf).trans ⟨fun a => (uniq _ a).symm,fun eq => eq.symm ▸ hx⟩
  · rintro ⟨w,wf,reads⟩
    refine bad ⟨w,wf,fun n hn i ei => ?_⟩
    obtain ⟨D,_,nd⟩ := fn.2.2 n hn
    obtain ⟨g,hg,entry⟩ := reads n hn D nd i ei
    have gf := ((((graph n D).mp nd).2 g.graph).mp hg).2.1
    exact ⟨_,(decode n D nd g gf).mp hg,entry⟩
end KY
